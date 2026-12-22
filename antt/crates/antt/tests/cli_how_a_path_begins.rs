



















                    "\nabbrev pub f : Type 1\nf = Type 0\n",
                    "c/src/inner/deep.antt",
                    "c/src/inner/deep.antt",
                    "c/src/inner/store.antt",
                    "c/src/Lib.antt",
                    "c/src/Lib.antt",
                    "c/src/Lib.antt",
                    "c/src/low.antt",
                    "c/src/low/low.antt",
                    "c/src/pa.antt",
                    "c/src/pa.antt",
                    "c/src/pa.antt",
                    "c/src/pa.antt",
                    "c/src/pa.antt",
                    "c/src/pa.antt",
                    "c/src/pa.antt",
                    "c/src/pa.antt",
                    "c/src/pa/kid.antt",
                    "c/src/pa/kid.antt",
                    "c/src/pa/kid.antt",
                    "c/src/pa/kid/deep.antt",
                    "c/src/pa/kid/inner.antt",
                    "c/src/pa/kid/sub.antt",
                    "c/src/R.antt",
                    "c/src/store.antt",
                    "c/src/U.antt",
                    "c/src/U.antt",
                    "c/src/U.antt",
                    "c/src/U.antt",
                    "c/src/U.antt",
                    "c/src/U.antt",
                    "c/src/U.antt",
                    "c/src/U.antt",
                    "c/src/U.antt",
                    "c/src/U.antt",
                    "c/src/U.antt",
                    "c/src/U.antt",
                    "c/src/U.antt",
                    "c/src/U.antt",
                    "c/src/U.antt",
                    "c/src/U.antt",
                    "c/src/U.antt",
                    "c/src/U.antt",
                    "c/src/U.antt",
                    "c/src/U.antt",
                    "c/src/U.antt",
                    "c/src/U/kid/inner.antt",
                    "from c.Top use T as Prim\nfrom Prim use t\nfrom package.Prim use Id as Same\n\nx : Prim\nx = t\n\ny : Same Prim x x\ny = refl\n",
                    "from c.Top use T as store\nfrom store.X use S\n",
                    "from c.Top use T\nfrom T use t\n\nx : T\nx = t\n",
                    "from package.store.X use S, s\n\nstore : S\nstore = s\n",
                    "from Q use T, t\nuse c.Top as Q\n\nx : T\nx = t\n",
                    "from R use t\nfrom Q use T as R\nuse c.Top as Q\n\nx : R\nx = t\n",
                    "from store.X use S, s\n\nstore : S\nstore = s\n",
                    "from store.X use S, s\nfrom c.store use Own, own\n\nx : Own\nx = own\n\ny : S\ny = s\n",
                    "from store.X use S\n\ndata D : Type 0 where\n  store : D\n",
                    "from T use t0\n\ndata T : Type 0 where\n  t0 : T\n",
                    "from Top use T, t\n\nx : T\nx = t\n",
                    "mod c\nmod kid\n\nfrom kid use *\nfrom sub use G\n",
                    "pub data D : Type 0 where\n  d : D\n",
                    "pub data G : Type 0 where\n  g : G\n",
                    "pub data G : Type 0 where\n  g : G\n",
                    "pub data G : Type 0 where\n  g : G\n",
                    "pub data G : Type 0 where\n  g : G\n",
                    "pub data LL : Type 0 where\n  two : LL\n",
                    "pub data Own : Type 0 where\n  own : Own\n",
                    "pub data Own : Type 0 where\n  own : Own\n",
                    "pub data store : Type 0 where\n  st : store\n",
                    "pub data store : Type 0 where\n  st : store\n",
                    "pub data U : Type 0 where\n  u : U\n\npub record R : Type 0 where\n  pub f : U\n\nabbrev pub f : Type 1\nf = Type 0\n",
                    "pub data U : Type 0 where\n  u : U\n\npub record R : Type 0 where\n  pub only : U\n",
                    "pub mod kid\n\nfrom kid use *\n\nx : K\nx = k\n",
                    "pub mod kid\n\nfrom kid use *\nfrom store.X use S, s\n",
                    "pub mod kid\n\nfrom kid use *\nfrom sub use G\n",
                    "pub mod kid\n\nfrom kid use K\n\nx : K\nx = kid.k\n",
                    "pub mod kid\n\nfrom kid.sub use G\n\nx : G\nx = kid.sub.g\n",
                    "pub mod kid\n\nfrom package.store.X use S, s\nfrom kid use *\n\nx : S\nx = s\n\ny : store\ny = st\n",
                    "pub mod kid\n\nfrom store.X use S, s\nfrom kid use *\n",
                    "pub mod kid\nfrom kid use x\n\npub p : Type 1\np = x\n\npub q : Type 1\nq = kid.x\n",
                    "pub mod low\n\npub data L : Type 0 where\n  two : L\n",
                    "pub mod low\npub mod U\n\npub data R : Type 0 where\n  two : R\n",
                    "pub mod store\npub mod U\n\nfrom store use Own, own\nfrom package.store.X use S, s\n\nx : Own\nx = own\n\ny : S\ny = s\n",
                    "pub mod Top\n\nfrom Top use T, t\n\nx : T\nx = t\n",
                    "pub mod Unit\npub mod Dec\n\nfrom Unit use K\nfrom Dec use D, d\n\nx : K\nx = Unit.k\n\ny : D\ny = d\n",
                    "use c as P\nfrom P.Top use T\n\nx : T\nx = P.Top.t\n",
                    "use c.A.X as Q\nfrom Q use S, s\n\nx : S\nx = s\n",
                    "use c.pa as up\nfrom up use K as L\n\npub data K : Type 0 where\n  k : K\n",
                    "use c.R\nfrom c.R use R\nfrom R use f as g, U\n\nt : R → U\nt = g\n",
                    "use c.Top as Q\nfrom Q use T, t\n\nx : T\nx = t\n",
                    "use c.Top as Q\npub use Q\n\nx : Q.T\nx = Q.t\n",
                    "use c.Top as store\n\nx : store.X.S\nx = x\n",
                    "use store as P\nfrom P.X use S\n\nx : S\nx = P.X.s\n",
                    "use store.X as store\n\nx : store.S\nx = store.s\n",
                    "use store\n\nx : store.X.S\nx = store.X.s\n",
                    "use store\nuse store\n\nx : store.X.S\nx = store.X.s\n",
                "`package.` must be followed by a library's name, and `Top` is neither `c` nor"
                "c/src/U.antt",
                "P",
                "P",
                "R",
                "use c.Top as Q\nfrom Q use T, t\n\npub x : T\nx = t\n",
                &[
                &[
                &["use t.R\nfrom t.R use R\nfrom R use f as g\n\npub p : Type 1\np = g\n"],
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
                ("c/src/A.antt", "pub use store.X\n"),
                ("c/src/inner.antt", "pub mod deep\n"),
                ("c/src/inner.antt", "pub mod deep\npub mod rel\n"),
                ("c/src/inner.antt", "pub mod shop\n"),
                ("c/src/inner.antt", "pub mod store\n"),
                ("c/src/inner/rel.antt", "from deep use D\n"),
                ("c/src/inner/shop.antt", ""),
                ("c/src/Lib.antt", "pub mod A\npub mod U\n"),
                ("c/src/Lib.antt", "pub mod inner\n"),
                ("c/src/Lib.antt", "pub mod inner\npub mod U\n"),
                ("c/src/Lib.antt", "pub mod inner\npub mod U\n"),
                ("c/src/Lib.antt", "pub mod pa\n"),
                ("c/src/Lib.antt", "pub mod pa\n"),
                ("c/src/Lib.antt", "pub mod pa\n"),
                ("c/src/Lib.antt", "pub mod pa\n"),
                ("c/src/Lib.antt", "pub mod pa\n"),
                ("c/src/Lib.antt", "pub mod pa\n"),
                ("c/src/Lib.antt", "pub mod pa\n"),
                ("c/src/Lib.antt", "pub mod pa\n"),
                ("c/src/Lib.antt", "pub mod pa\n"),
                ("c/src/Lib.antt", "pub mod pa\n"),
                ("c/src/Lib.antt", "pub mod pa\npub mod pl\n"),
                ("c/src/Lib.antt", "pub mod pb\n"),
                ("c/src/Lib.antt", "pub mod pc\n"),
                ("c/src/Lib.antt", "pub mod R\npub mod U\n"),
                ("c/src/Lib.antt", "pub mod Top\n\nx : Top.T\nx = Top.t\n"),
                ("c/src/Lib.antt", "pub mod Top\npub mod inner\n"),
                ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
                ("c/src/Lib.antt", "pub mod U\n"),
                ("c/src/Lib.antt", "pub mod U\n"),
                ("c/src/Lib.antt", "pub mod U\n"),
                ("c/src/Lib.antt", "pub mod U\n"),
                ("c/src/Lib.antt", "pub mod U\n"),
                ("c/src/Lib.antt", "pub mod U\n"),
                ("c/src/Lib.antt", "pub mod U\n"),
                ("c/src/Lib.antt", "pub mod U\n"),
                ("c/src/Lib.antt", "pub mod U\n"),
                ("c/src/Lib.antt", "pub mod U\n"),
                ("c/src/Lib.antt", "pub mod U\n"),
                ("c/src/Lib.antt", "pub mod U\n"),
                ("c/src/pa.antt", "pub mod kid\n"),
                ("c/src/pa.antt", "pub mod kid\n\nfrom kid use K\n"),
                ("c/src/pa.antt", "pub mod kid\n\nx : kid.deep.G\nx = x\n"),
                ("c/src/pa/Dec.antt", "pub data D : Type 0 where\n  d : D\n"),
                ("c/src/pa/kid.antt", ""),
                ("c/src/pa/kid.antt", "mod deep\n"),
                ("c/src/pa/kid.antt", "pub data K : Type 0 where\n  k : K\n"),
                ("c/src/pa/kid.antt", "pub data K : Type 0 where\n  k : K\n"),
                ("c/src/pa/kid.antt", "pub mod inner\npub use inner as sub\n"),
                ("c/src/pa/kid.antt", "pub mod sub\n"),
                ("c/src/pa/kid.antt", "pub mod sub\npub use sub as store\n"),
                ("c/src/pa/kid/sub.antt", ""),
                ("c/src/pa/Unit.antt", "pub data K : Type 0 where\n  k : K\n"),
                ("c/src/pb.antt", "pub mod kid\n\nfrom pb.kid use K\n"),
                ("c/src/pb/kid.antt", "pub data K : Type 0 where\n  k : K\n"),
                ("c/src/pc.antt", "pub mod kid\n\nx : kid.K\nx = kid.k\n"),
                ("c/src/pc/kid.antt", "pub data K : Type 0 where\n  k : K\n"),
                ("c/src/pl.antt", "mod kid\nuse c.pa.kid\n"),
                ("c/src/pl/kid.antt", ""),
                ("c/src/U.antt", "from Top use T, t\n\nx : T\nx = t\n"),
                ("c/src/U.antt", "mod store\n\nx : store.X.S\nx = x\n"),
                ("c/src/U.antt", "use A.x as B\nuse B.y as A\n"),
                ("c/src/U.antt", "use c.inner.shop\nfrom shop.X use S, s\n"),
                ("c/src/U.antt", "use c.inner.store\nfrom store.X use S, s\n"),
                ("c/src/U.antt", "use c.Top as Prim\n"),
                ("c/src/U.antt", "use store\nfrom store use X as store\n"),
                ("c/src/U.antt", "x : Top.T\nx = Top.t\n"),
                ("c/src/U.antt", text),
                ("c/src/U/c.antt", ""),
                ("c/src/U/kid.antt", "pub mod inner\npub use inner as sub\n"),
                ("c/src/U/store.antt", ""),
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
                ],
                ],
                TOP,
                TOP,
                TOP,
                TOP,
                TOP,
                TOP,
                TOP,
                TOP,
                TOP,
                TOP,
                TOP,
                TOP,
                TOP,
                TOP,
                TOP,
            "`Prim` already names module `Prim` here; choose another name (`use c.Top as …`)",
            "`Top.T`",
            "`Top` is a module at the top of the library `c`, and is not in scope here",
            "`Top` is a module at the top of the library `c`, and is not in scope here",
            "a `mod` line declares a child module of that name",
            "A declaration is nearer than a library, so this one would cover it: begin that line's path with `package.store`",
            "above",
            "above",
            "antt-test-how-a-path-begins-{tag}-{}",
            "begin that line's path with `package.store`",
            "begin the path `package.c.U.kid.sub`",
            "below",
            "below",
            "chain",
            "child",
            "circle",
            "circle-of-one-name",
            "covered",
            "covers",
            "cycle",
            "data type `T` has no constructor `X.S`",
            "declared",
            "declared",
            "declared-constructor",
            "declared-type",
            "deep",
            "from c use L, two\nuse c.low as c\n\nx : L\nx = two\n",
            "From here it is `c.pb`",
            "further",
            "glob",
            "glob-beside-the-word",
            "glob-covers",
            "glob-covers-by-a-module",
            "grandchild",
            "Here `store` stands for `c.Top`, which is nearer than the library `store`: the library is written `package.store`",
            "Here `store` stands for `c.U.store`, which is nearer than the library `store`: the library is written `package.store`",
            "import cycle",
            "is private to `c.pa.kid` and the modules below it",
            "item",
            "library-as",
            "mid",
            "module `c.inner.shop` has no `X` that can be named from here. A file is a module only by a line of the module above it: if there is such a file, `c.inner.shop` wants `mod X` or `pub mod X`\n",
            "module `c.inner.store` has no `X` that can be named from here. A file is a module only by a line of the module above it: if there is such a file, `c.inner.store` wants `mod X` or `pub mod X`. Here `store` stands for `c.inner.store`, which is nearer than the library `store`: the library is written `package.store`",
            "module `deep`: not found: `deep` is no child of the module that writes it",
            "module `T`: not found",
            "not-covered",
            "one-name",
            "one-spelling",
            "own-by-the-top",
            "own-library-as",
            "own-name",
            "own-name-alone",
            "P",
            "P/kid",
            "passed-on",
            "prelude",
            "prim",
            "prim-for-a-module",
            "R",
            "root",
            "rooted",
            "shared",
            "sibling",
            "term-child",
            "term-private-below-a-child",
            "term-root",
            "term-top",
            "term-under-a-child",
            "term-under-an-alias",
            "the glob of `c.pa.kid` brings `store`, which is the first name of a `use` line of this file, where it means the library `store`. What a glob brings is nearer than a library, so it would cover that one: begin that line's path with `package.store`",
            "The glob of `c.pa.kid` brings `sub`, but the path of a `use` line begins with no name that only a glob brings",
            "the lines go round in a circle",
            "the lines go round in a circle",
            "through-a-glob",
            "through-a-glob-under-a-cover",
            "top",
            "twice",
            "type",
            "use c.low as c\nfrom c use L, two\n\nx : L\nx = two\n",
            "use c.low as c\nfrom c.low use LL, two\n\nx : LL\nx = two\n",
            "use c.low as c\nfrom package.c use R, two\n\nx : R\nx = two\n",
            "What a glob brings is nearer than a library",
            "{header}: {said}"
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &[
            &["  pub only : U\n  pub f : U\n"],
            &["  pub only : U\n"],
            &["from dep.K use Y, y0\n"],
            &["use t.M as dep\nfrom dep.K use Y, y0\n"],
            &["x : Type 1\nx = Type 0"],
            &["x : Type 2\nx = Type 1"],
            (
            (
            (
            (
            ("A", &["pub use dep.K\n"]),
            ("c/src/Lib.antt", "pub mod store\n"),
            ("c/src/Lib.antt", "pub mod Top\npub mod U\n"),
            ("c/src/Lib.antt", "pub mod U\n"),
            ("c/src/store.antt", ""),
            ("c/src/store.antt", "pub mod X\n\nx : Nope\n"),
            ("c/src/store/X.antt", "y : Nope\n"),
            ("c/src/U.antt", "from store.X use S\n"),
            ("M", &["pub mod K\n"]),
            ("M", &["pub mod K\n"]),
            ("M/K", &[Y_TOO]),
            ("M/K", &[Y_TOO]),
            ("Other", &[Y_TOO]),
            ("P", &["from dep.K use Y, y0\n", READS_Y]),
            ("P", &["use t.A.K as Q\nfrom Q use Y, y0\n", READS_Y]),
            ("P", &["use t.M as dep\nfrom dep.K use Y, y0\n", READS_Y]),
            ("P/kid", &["abbrev pub x : Type 1\nx = Type 0\n"]),
            ) && said.contains("`package.c.Top`"),
            ),
            ),
            ),
            ),
            ],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            ][..],
            antt_elab::session::check_library(&project, c, opts).unwrap_or_else(|e| panic!("{e}"));
            common::unique()
            DEP[0],
            DEP[0],
            DEP[0],
            DEP[1],
            DEP[1],
            DEP[1],
            let module = checked.modules.iter().find(|m| m.name == name);
            module.map(|m| m.accepted())
            r#"{"name": "mid", "src": ".", "mounts": {"store": "../store"}}"#,
            said.contains(
            tag,
            TOP,
            wrong.push(format!("{tag}: {code:?}: {said}"));
        "antt-project.json",
        "ANTT_PATH_CASES",
        "gone-through",
        "how-a-path-begins",
        "stray",
        "whole-roots",
        "{said}"
        "{}{}",
        "{}{}",
        &[
        &[
        &[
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
        ("after", "from c.Top use T\nfrom package.Top use t"),
        ("alias", "use package.Top as Y\nfrom c.Top use T, t"),
        ("before", "from package.Top use t\nfrom c.Top use T"),
        ("c", r#"{"name": "c", "mounts": {"mid": "../mid"}}"#),
        ("escaped", "from package.«store».X use S, s", "x : S\nx = s"),
        ("group", "from package.store use X.S, X.s", "x : S\nx = s"),
        ("module", "use package.store.X", "x : X.S\nx = X.s"),
        ("no-group", "use package.Top\nfrom c.Top use T, t"),
        ("other", "from package.store.X use S, s", "x : S\nx = s"),
        ("own", "from package.c.Top use T, t", "x : T\nx = t"),
        ("plain", "from store.X use S, s", "x : S\nx = s"),
        ("top", "from package.Top use T, t"),
        ("two-groups", "from package.Top use T.t\nfrom c.Top use T"),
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
        .arg(root.join("c/src"))
        .arg(root.join("c/src/U.antt"))
        .args(["check", "--no-cache"])
        .args(args)
        .env("ANTT_CACHE_DIR", "/nonexistent/antt-cli-how-a-path-begins")
        .env("ANTT_CACHE_DIR", "/nonexistent/antt-cli-how-a-path-begins")
        .expect("antt runs");
        .expect("antt runs");
        .join(format!(
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .output()
        .output()
        // (nothing is said of a library where there is none of that name)
        // (what that refusal says to write is spelled for the file: under `mod c` the path begins at the libraries)
        // `Prim` is a first name like any other: an item that a line brings under that word covers the prelude's module, which `package.` reaches
        // a `use` line goes through no declaration of the file
        // a chain of lines, each written above the one that it goes through
        // a child and a module that a line brings are two things of one spelling
        // a child heads a path in a term with no `use` line, in the root too
        // a child may be spelled like a type of the prelude's: it heads a `use` path, and in a term what is no member of the type is the child's
        // a constructor is a declaration too
        // a declaration spelled like the first name of a `use` line that means a library
        // a leaf's own name is no candidate for its own first name: both read the library
        // a library under another name heads a path
        // a module at the top may be spelled like a library: it covers the library in the root, where it is in scope, and nowhere else
        // a module at the top of the library, from below the root
        // a module that a line brings covers a library of its spelling in the other lines
        // a parent's glob names its child short
        // a path goes through a name that another line brings, above it or below it
        // a path of one name brings what it stands for under the name as it is written
        // a sibling is not in scope
        // a term that goes through a child to a private module is told what a `use` line is told
        // a term under a cover is told of the library as a `use` line is: under a child, and under a name that a line brings
        // a type that a line brings heads a path to its constructor
        // and the path goes on to the child's own child
        // behind `package.` a library's name is out of a declaration's reach
        // behind a name that an item and a module share, the item's members come first and then the module's names: `f` is the field, `U` the module's
        // in a term too a module at the top is not in scope below the root
        // no module is brought under the prelude's own qualifier
        // no path begins with a name that only a glob brings
        // so does a module below the root, in a `use` line and in a term
        // so does a module that another module passes on
        // so does the file's own library
        // so from deep below the root; and for the writer's own name, by way of the top
        // so with a module that a glob brings, whichever line stands first
        // the library beside an item of it under the library's name (rustc 1.95 refuses `use lib; use lib::two as lib;` too)
        // the root names its child
        // the same line twice is no circle
        // two lines that go through one another
        // two modules that import one another, each by a short path
        // what a glob brings is nearer than a library too, and the header does not show it
        // what a glob brings may be spelled like a library that a line names behind `package.`
        // what a line brings is no module
        ["c.store", "c.store.X"].map(|name| {
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        assert!(
        assert_eq!(code, Some(0), "{header}: {said}");
        assert_eq!(code, Some(0), "{tag}: {said}");
        assert_eq!(code, Some(0), "{tag}: {said}");
        assert_eq!(code, Some(1), "{header}: {said}");
        assert_eq!(code, Some(1), "{said}");
        assert_eq!(code, Some(exit), "{said}");
        assert_eq!(said.contains("write `(c).T`"), exit == 1, "{said}");
        CASES.iter().map(|case| (case, &Under::PLAIN)),
        edit: (
        edit: (
        edit: (
        edit: ("@antt-project.json", &[r#","mounts":{"dep":"dep"}"#], &[""]),
        edit: ("A", &["pub use dep.K\n"], &["pub use t.Other as K\n"]),
        edit: ("P", &["from dep.K"], &["from package.dep.K"]),
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[DEP[0], DEP[1], ("P", &["from dep.K use Y, y0\n", READS_Y])],
        if code != Some(1) || !said.contains(wanted) {
        let (code, said) = antt(&root, &["check", "--no-cache"]);
        let (code, said) = antt(&root, &["check", "--no-cache"]);
        let (code, said) = antt(&root, &["check", "--no-cache"]);
        let (code, said) = antt(&root, &["check", "--no-cache"]);
        let (code, said) = check_c(&root);
        let (code, said) = check_c(&root);
        let (code, said) = check_c(&root);
        let _ = std::fs::remove_dir_all(&root);
        let _ = std::fs::remove_dir_all(&root);
        let _ = std::fs::remove_dir_all(&root);
        let _ = std::fs::remove_dir_all(&root);
        let _ = std::fs::remove_dir_all(&root);
        let _ = std::fs::remove_dir_all(&root);
        let _ = std::fs::remove_dir_all(&root);
        let c = project.library("c").expect("a library");
        let checked =
        let from = said.find("`nosuch`").unwrap_or_else(|| panic!("{said}"));
        let opts = antt_elab::session::CheckOptions::on(stack);
        let path = root.join(file);
        let path = root.join(file);
        let project = antt_elab::project::Project::read(&file).expect("a project file");
        let root = project("nothing", &format!("{header}\n\nx : T\nx = x\n"));
        let root = project(tag, &format!("{header}\n\nx : T\nx = t\n"));
        let root = project(tag, &format!("{header}\n\n{body}\n"));
        let root = project_of(
        let root = project_of("star", &[top, ("c/src/U.antt", &text)]);
        let root = project_of(tag, files);
        let root = project_of(tag, files);
        name: "a module that is passed on becomes another, and a line goes through a name for it",
        name: "a name of a child changes its type, and the parent names the child short",
        name: "a record gets a field, which covers the module's name behind the name that the two share",
        name: "an alias comes that covers the library",
        name: "the dependency is no longer declared",
        name: "the word comes, and the line reads the library again",
        r#"{"name": "c", "src": "c/src", "mounts": {"store": "store"}}"#,
        said.contains(r#"add "store", with its folder, to "mounts""#),
        said[from..].lines().next().expect("a line").to_string()
        std::fs::create_dir_all(path.parent().expect("in a folder")).expect("a folder");
        std::fs::create_dir_all(path.parent().expect("in a folder")).expect("a folder");
        std::fs::write(path, text).expect("a file");
        std::fs::write(path, text).expect("a file");
        std::fs::write(root.join(folder).join("antt-project.json"), project).expect("a file");
        String::from_utf8_lossy(&o.stderr)
        String::from_utf8_lossy(&o.stderr)
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stdout),
        told("from nosuch.X use T"),
        told("from package.nosuch.X use T"),
        two_libraries: false,
        two_libraries: false,
        two_libraries: true,
        two_libraries: true,
        two_libraries: true,
        two_libraries: true,
        }
        })
    (o.status.code(), said)
    (o.status.code(), said)
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // (`ANTT_PATH_CASES=words` runs only the cases whose names hold those words)
    // (also beside a line that names the module without the word, on either side of it)
    // (behind `package.` the module's own scope is not asked, so it is not spoken of)
    // (the root takes from the file, so the file cannot have it)
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    all_tell_the_same(
    assert!(
    assert!(!said.contains("warning"), "{said}");
    assert!(behind.ends_with("leave `package.` out") && !behind.contains("is no child"));
    assert!(plain.contains("is no child"), "{plain}");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert_eq!(accepted, [Some(false), Some(false)]);
    assert_eq!(after, text);
    assert_eq!(code, Some(0), "{said}");
    assert_eq!(code, Some(0), "{said}");
    assert_eq!(code, Some(1), "{said}");
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    for (file, text) in files {
    for (folder, project) in [
    for (tag, files) in [
    for (tag, files, wanted) in [
    for (tag, header) in [
    for (tag, header, body) in [
    for (tag, text) in [
    for (text, exit) in [(text.to_string(), 1), (text.replace("c.T", "(c).T"), 0)] {
    let (behind, plain) = (
    let (code, said) = antt(&root, &["check", "--no-cache"]);
    let (code, said) = antt(&root, &["fmt"]);
    let (code, said) = check_c(&root);
    let _ = std::fs::remove_dir_all(&root);
    let _ = std::fs::remove_dir_all(&root);
    let _ = std::fs::remove_dir_all(&root);
    let _ = std::fs::remove_dir_all(&root);
    let accepted = antt_terms::with_large_stack(move |stack| {
    let after = std::fs::read_to_string(root.join("c/src/U.antt")).expect("a file");
    let file = root.join("antt-project.json");
    let mut wrong: Vec<String> = Vec::new();
    let o = Command::new(common::antt_program())
    let o = Command::new(common::antt_program())
    let root = option_env!("CARGO_TARGET_TMPDIR")
    let root = project("fmt", text);
    let root = project(tag, "");
    let root = project_of(
    let root = project_of(
    let root = project_of(
    let said = format!(
    let said = format!(
    let text = "from package.store.X use S, s\n\nx : S\nx = s\n";
    let text = "record C : Type 1 where\n  T : Type 0\n\nrecord M : Type 1 where\n  c : C\n\nrecord A : Type 1 where\n  m : M\n  open m use *\n  x : c.T\n";
    let told = |header: &str| {
    let top = ("c/src/Lib.antt", "mod U\nfrom U use *\n");
    let write = |file: &str, text: &str| {
    root
    root
    std::fs::create_dir_all(root.join("mid")).expect("a folder");
    std::fs::remove_dir_all(root.join("c/src")).expect("the folder that was just made");
    write(
    write("c/src/Lib.antt", "pub mod Top\npub mod U\n");
    write("c/src/Top.antt", "pub data T : Type 0 where\n  t : T\n");
    write("c/src/U.antt", text);
    write("store/antt-project.json", r#"{"name": "store"}"#);
    write("store/src/Lib.antt", "pub mod X\n");
    write("store/src/X.antt", "pub data S : Type 0 where\n  s : S\n");
    }
    }
    }
    }
    }
    }
    }
    }
    });
    },
    },
    },
    },
    },
    },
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `c`, which depends on `store`, and `store`.
//! How a `use` path begins (docs/packaging.md §2.2), through the built binary and the file system: over a project of two libraries,
/// 1.95 reads `use lib::low as lib; use lib::two;` so, in either order.)
/// `antt ARGS c/src/U.antt` in `root`: the exit code, and all that was printed.
/// `antt check --no-cache` of the library `c`: the exit code, and all that was printed.
/// `antt fmt` keeps the word.
/// A check of a whole library names each module whole. Named short, a module at the top that is spelled like a library which its own declares would be taken for that library's
/// A field that a `*` brings yields to the file's own library, and the refusal says how the field is written.
/// A leaf is used if its name begins the path of a used leaf: without it that path would mean something else, or nothing. So it draws no warning that nothing uses it.
/// A library of the project that the file's own does not declare is told with the remedy, also where a file of that name lies at the top of the file's own library and no `mod`
/// A line gives a module the name of the library. In that line the first name is the library's. In every other line of the header, above it or below it, the first name is the
/// A path's first name is read in the scope of the module that writes it: its `mod` children, and the modules that its `use` lines bring. Then come the libraries.
/// A project of the libraries `c`, which depends on `store`, and `store`, with the files `files` beside `store`'s own: each a path below the project's folder, and its text.
/// A type with one constructor, and one of the same names with two: which of the two a text reads shows in its checked file.
/// Behind `package.` a `use` path begins at the libraries: the file's own, by its name, and those that it declares. A module at the top of the file's own library is none, and the
/// line names it.
/// module's, and `package.` reaches the library. Each of the three modules has a constructor `two` of a type of its own, so the text checks only if the right one is read. (rustc
/// refusal says how it is written.
/// root, and go unchecked. `antt-export` checks a library this way. Here that module and one below it do not check.
/// same over the old cache, with `--no-cache` and into a new cache: `common/edited.rs`. In all but the first two the text of the reader `P` stays as it is.
/// The project in a fresh folder. `c` has the top modules `Top` and `U`, and `U`'s text is `text`.
/// What a path's first name means can change with one edit: of the file's own header, of another module's text, of the project file. How a case is run, and what must be the
/// What is not in the writer's scope and is no library is refused, and the refusal says how it is written.
];
const CASES: &[Case] = &[
const DEP: [(&str, &[&str]); 2] = [("@dep/Lib", &["pub mod K\n"]), ("@dep/K", &[Y])];
const READS_Y: &str = "\npub p : Y\np = y0\n";
const TOP: (&str, &str) = ("c/src/Top.antt", "pub data T : Type 0 where\n  t : T\n");
const Y: &str = "pub data Y : Type 0 where\n  y0 : Y\n";
const Y_TOO: &str = "pub data Y : Type 0 where\n  y0 y1 : Y\n";
fn a_check_over_the_cache_tells_what_a_check_from_scratch_tells() {
fn a_field_that_is_named_like_the_library_is_told_its_brackets() {
fn a_first_name_goes_by_the_leaf_and_not_by_the_spelling() {
fn a_first_name_is_read_in_the_writers_own_scope() {
fn a_first_name_that_is_not_in_scope_is_refused() {
fn a_leaf_that_another_leaf_goes_through_is_used() {
fn a_library_is_checked_with_its_modules_that_are_spelled_like_a_dependency() {
fn an_undeclared_library_is_told_with_the_remedy_beside_a_stray_file() {
fn antt(root: &Path, args: &[&str]) -> (Option<i32>, String) {
fn behind_the_word_a_use_path_begins_at_the_libraries() {
fn check_c(root: &Path) -> (Option<i32>, String) {
fn project(tag: &str, text: &str) -> PathBuf {
fn project_of(tag: &str, files: &[(&str, &str)]) -> PathBuf {
fn the_formatter_keeps_the_word_behind_use() {
mod common;
use common::edited::{Case, Under, all_tell_the_same};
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
