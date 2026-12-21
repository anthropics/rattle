















































































































                                Box::leak(Box::new([(name, "")]));
                            "{n}, {scene}, pub {public}, the child there {child}, {way:?}"
                            built("F.P", &[], &[], decls)
                            Files::memory(&[]),
                            let decls: &'static [(&'static str, &'static str)] =
                            let name: &'static str = Box::leak(n.to_string().into_boxed_str());
                            roots.clone(),
                            run(child, &fresh.0),
                            Some((d.to_path_buf(), way)),
                            vec![world(child)],
                            warm,
                        "built" => format!("pub t : Type 1\nt = {path}.{n}\n"),
                        "built" => {
                        "{root} {tag}: after, {}: {found:?}, from the cache: {from_cache}",
                        "{what}, {root}, {}",
                        "{what}, {root}, {}: over the cache {warm:?}, from nothing {cold:?}",
                        "{when}: {found:?}, from the cache: {from_cache}"
                        &format!("{tag}: before, {}", said(way)),
                        &held,
                        (held.into_iter().map(|(n, w, _)| (n, w))).collect::<Vec<_>>()
                        );
                        );
                        .collect::<String>(),
                        .iter()
                        .map(|(n, _)| format!("{n} "))
                        _ => format!("pub t : Type 0\nt = Id _ {path}.{n}.y {path}.{n}.y\n"),
                        _ => text("F.P", &p),
                        assert_eq!(
                        cached,
                        crate::span::Handle(0),
                        found.contains(wrong) && !from_cache,
                        from_the_cache,
                        held.sort();
                        let fresh = TempDir::new(&format!("given-comes-cold-{}-{}", way.0, way.1));
                        let m = text(&format!("F.P.{stem}"), kid);
                        let mut held = check(
                        let warm = run(child, &dir.0);
                        mods.push(if public { m } else { m.private() });
                        mods.push(text("F.P.G", b));
                        of(&held, root).2,
                        root,
                        said(way)
                        said(way)
                        said(way)
                        text("F.O", "pub data W0 : Type 0 where\n  y : W0\n"),
                        text("F.Q", &format!("use F.P as Q\n\n{}", r("Q"))),
                        text("F.R", &r("F.X.PP")),
                        text("F.X", "pub use F.P as PP\n"),
                        text("F.Z", &r("F.P")),
                        text,
                        }
                    "abbrev pub K : Type 1\nK = Type 0\n\nabbrev pub other : Type 1\nother = Type 0\n",
                    "F.A",
                    "F.Goes",
                    "F.Module",
                    "from F.Face.K use routine\n\nx : Type 1\nx = routine\n",
                    "from F.Lib.K use routine\n\nx : Type 1\nx = routine\n",
                    ("pub", "P.A.hid", ""),
                    ("pub", "P.A.PrivT.pc", ""),
                    ("pub", "P.A.Rec.privf", ""),
                    ));
                    ));
                    );
                    );
                    );
                    )],
                    ..BuiltModule::default()
                    .collect();
                    .map(|s| s.to_string())
                    // (a tree that cannot be read is told when the module is filled)
                    [item] => g.global(item.global, at),
                    ];
                    _ => return Err(Refusal::new(at, "no such import")),
                    accepted(
                    assert!(
                    assert_eq!(
                    assert_eq!(of(&held, root).1, "", "{what}, {root}, before the edit");
                    at: crate::span::Handle(1).into(),
                    crate::span::Handle(0),
                    decls
                    for child in [false, true] {
                    if child {
                    if let Some(b) = &below {
                    imports: stated(&m.imports),
                    let (_, found, from_cache) = of(&held, "F.ByLeaf");
                    let dir = TempDir::new(&format!("given-comes-{}-{}", way.0, way.1));
                    let mut mods = vec![
                    let r = |path: &str| match scene {
                    let run = |child: bool, d: &std::path::Path| {
                    mods.push(match scene {
                    module: module.clone(),
                    None => found.is_empty() && *from_cache,
                    off.push(format!(
                    off.push(format!(
                    reads: ghost_leaves(&text, &places, true).unwrap_or_default(),
                    Some((_, "")) => found.is_empty() && !from_cache,
                    Some((_, wrong)) => found.contains(wrong) && !from_cache,
                    stretches: vec![crate::plugin::Stretch::at_the_margin(
                    Tree::new("F", mods)
                    uses: m.uses.iter().cloned().map(super::stated_use).collect(),
                    }
                    }
                    }
                    });
                    };
                    };
                "F.A",
                "F.ByAlias",
                "F.Code",
                "F.Code",
                "F.E",
                "F.Ecode",
                "F.Lib",
                "F.Pick",
                "Fine",
                "from F.A use K, k\n\npub routine : K\nroutine = k\n",
                "from F.A use K, k\n\npub routine : K\nroutine = k\n",
                "from F.A use K, Unit\nfrom F.E use a_b, ab, routine\n\nabbrev pub pick : a_b → Type 0\npick ab = K\npick routine = Unit\n",
                "from F.E use a_b, ab\n\nabbrev pub routine : a_b\nroutine = ab\n",
                "from P.A use Col, red, Rec\nx : Rec\nx = record { openf = red; privf = red }\n",
                "from P.A use Col, red\nfrom P.PassD use wide\nx : Id Col wide red\nunfolding wide\nx = refl\n",
                "from P.A use IsRed, shut\nx : IsRed\nunfolding shut\nx = refl\n",
                "from P.A use IsRed\nfrom P.SD2 use shut\nx : IsRed\nunfolding shut\nx = refl\n",
                "from P.PassD use ownabs\nx : Id (Type 1) ownabs (Type 0)\nunfolding ownabs\nx = refl\n",
                "from Y.HidSyn use syntax ⟦◌⟧\nx : Type 1\nx = ⟦Type 0⟧\n",
                "from Y.Syn use syntax ⟦◌⟧\nx : Type 1\nx = ⟦Y.Syn.H.secret⟧\n",
                "from Y.Syn use syntax ⟦◌⟧\nx : Type 1\nx = ⟦Y.Syn.hid2⟧\n",
                "from Y.Syn use syntax ⟦◌⟧\nx : Type 1\nx = ⟦Y.Syn.open2⟧\n",
                "from «package».Syn use syntax ⟦◌⟧\n\nx : Type 1\nx = ⟦◌⟧\n",
                "glob item",
                "glob row",
                "M2",
                "M4",
                "M6",
                "M7",
                "M8",
                "module `S.Root.Alias` has no `T` that can be named from here",
                "P.SD",
                "package.Alone",
                "package.F.A.{K}",
                "package.F.Code as a_b",
                "package.F.E.{a_b}",
                "pub data a_b : Type 0 where\n  ab : a_b\n  routine : a_b\n",
                "pub data G : Type 0 where\n  g : G\n\ndata W : Type 0 where\n  w : W\n",
                "pub data K : Type 0 where\n  k : K\n\npub data Unit : Type 0 where\n  one : Unit\n",
                "pub data Same : Type 0 where\n  same : Same\n\nabbrev pub other : Type 1\nother = Type 0\n",
                "pub data T : Type 0 where\n  t : T\n\npub data U : Type 0 where\n  u : U\n",
                "pub from F.A use K, k, Unit, one\npub use F.Code as K\npub use F.More as Unit\npub use F.Only\npub use F.Extra as Dec\n",
                "pub from F.P.G use *\n".to_string(),
                "pub from F.P.G use *\n".to_string(),
                "S.Far",
                "S.Root.Mixed",
                "S.Root.Same",
                "S1",
                "S2",
                "S3",
                "stated-leaves-{}-{}-{}",
                &[
                &[],
                &[],
                ("", "P.A.wide", ""),
                ("", "P.Hid", "H"),
                ("pub", "P.A.shut", ""),
                ("pub", "P.A.shut", ""),
                ("pub", "P.Hid.secret", ""),
                (ends_at.0.whole(), ends_at.0.spelled()),
                (m.name.clone(), wrong(&m.stopped, &m.decls), from_cache)
                (passes, "P.B", "BB"),
                (passes, "P.Hid.secret", ""),
                (Some(whole), path)
                (unfolds, "P.A.wide", ""),
                ),
                ),
                ),
                )],
                ..BuiltModule::default()
                ..Default::default()
                ..Default::default()
                ..Default::default()
                .collect()
                .collect()
                .filter(|(name, _)| !name.contains('.'))
                .filter_map(|m| Some((below(m)?, m.public)))
                .map(|(name, public)| Child { name, public })
                .map(|module| crate::plugin::BuiltImport {
                .replace("= W", "= W.k"),
                .replace("from F.P.H ⊥ use k as W", "use F.P.H ⊥ as W")
                ["F.P", "F.Z"].map(|name| of(&held, name).1.clone())
                ],
                _ => None,
                _ if marks.contains("as-item") => Some(LeafForm::Item),
                _ if marks.contains("as-module") => Some(LeafForm::Module),
                accepted(&held, app, true, &before);
                accepted(&held, root, cached, &format!("before, {}", said(way)));
                accepted(&held, root, cached, &format!("before, {}", said(way)));
                accepted(&held, top, cached, &before);
                accepted(&run(NEAR), "F.ByLeaf", cached, &when);
                assert_eq!(run(with_it, &kept), cold, "{when}");
                at: Span::default(),
                built("F.Data", &[], &[("pub", "F.Lib.K", "")], &[]),
                built("F.Face", &[], &[(marks, "F.Lib.K", "")], &[]),
                check(Files::memory(&[]), trees(far), roots.clone(), cache)
                check(Files::memory(&[]), trees, roots.clone(), cache)
                check(Files::memory(&[]), vec![readers(), s], roots, cache)
                cold
                control(&dir.0);
                control(&dir.0);
                control(&kept.0);
                deps,
                Err(_) => "-",
                false => Vec::new(),
                for root in &roots {
                for root in &roots {
                for way in WAYS {
                g.set_abstract();
                g.set_private();
                g.set_unfoldable();
                if !as_said {
                if warm != cold {
                imports: stated(imports),
                imports_count: true,
                imports_count: true,
                in_the_table_of.map(|t| (Some(t), t))
                instead: ToBringTheModule::GiveItAsAModule,
                let (_, found, from_cache) = of(&held, root);
                let (roots, cache) = (strings(&["F.P", "F.Z"]), Some((dir.0.clone(), way)));
                let (text, places) = ghost_text(trees, ty, body);
                let (warm, cold) = (&of(&warm, root).1, &of(&cold, root).1);
                let as_said = match anew.iter().find(|(name, _)| name == root) {
                let cache = Some((dir.0.clone(), way));
                let cache = Some((dir.0.clone(), way));
                let cache = Some((dir.clone(), way));
                let cold = run(with_it, &empty);
                let empty = TempDir::new(&format!("given-cold-{scene}-{}-{}", way.0, way.1));
                let from_cache = matches!(m.origin, ModuleOrigin::Artifact { .. });
                let held = check(Files::memory(&[]), world(with_it), roots, cache);
                let held = run(before, &kept.0);
                let held = run(ROOT);
                let mut s = specs(ROOT);
                let roots = readers().tried.clone();
                let roots: Vec<String> = (["F.P", "F.X", "F.Z", "F.Q", "F.R"].iter())
                let trees = vec![readers(), specs(root), library_l()];
                let when = format!("scene {scene}, with the child: {with_it}, {}", said(way));
                let when = format!("{tag}: before, {}", said(way));
                let world = |child: bool| -> Tree {
                mods.extend([text("F.P.G", KK), text("F.P.H", h)]);
                module: module.to_string(),
                name: name.into(),
                None => accepted(&held, "F.ByLeaf", true, &when),
                None => Err(Refusal::new(at.body, format!("`{module}` is not lent"))),
                None => m.term(&mut names, &mut g, at, &scope)?,
                Ok(_) => "pub",
                Ok(table) if table.whole => "all",
                panic!("no matter: {}", e.words())
                panic!("no matter: {}", e.words())
                panic!("{finding:?}")
                panic!("{finding:?}")
                path: ends_at,
                return Ok(());
                s,
                s.at("S.Root.Near").made = Made::Text(near.into());
                Some((module, x)) => match m.named(module, &super::nm(x))[..] {
                Some(_) => Ok(cx.group().universe(Level::num(0), at.whole)),
                Some(BuiltModule {
                Some(data.clone()),
                Some(format!("pub use F.O as {stem}\n")),
                Some(wrong) => {
                source: Source::Plugin,
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                table,
                table.as_ref().map(|t| (t.0.whole(), t.0.spelled())),
                text(
                text(
                text(
                text("F.A", "abbrev pub K : Type 1\nK = Type 0\n"),
                text("F.Code", "abbrev pub routine : Type 1\nroutine = Type 0\n"),
                text("F.Code", "abbrev pub routine : Type 1\nroutine = Type 0\n"),
                text("F.Fine", "from F.Lib use other\n\nx : Type 1\nx = other\n"),
                text("F.Item", "from F.Face use K\n\nx : Type 1\nx = K\n"),
                text("F.Laws", "pub use F.Code as K\n"),
                text("F.Lib", "pub from F.A use K\npub use F.Laws.K\n"),
                text("F.Lib", lib),
                text("F.Plain", "use F.Lib.K\n\nx : Type 1\nx = K.routine\n"),
                text("F.Shy", "from F.A use K\npub use F.Laws.K\n"),
                Tree::new("F", Vec::new()).with(leaves.iter().map(made).collect()),
                true => vec!["⟦◌⟧".into()],
                uses: ghost_leaves(&text, &places, false)?,
                uses: uses.iter().cloned().map(super::stated_use).collect(),
                way.0,
                way.1
                what.replace(' ', "-"),
                }
                }
                }
                }
                }
                }
                })
                })
                },
                };
                };
            "",
            "",
            "`_` in module `_` is no item that a `_` line can bring in",
            "`A.t` in module `S.Root` is no item that a `use` line can bring in: `A` has a constructor `t`, but this module does not pass it on under that name",
            "`a_b` is already a name of this module (a `use` line brings a module under it)",
            "`a_b` is already a name of this module (a `use` line brings a module under it)",
            "`a_b` is already a name of this module (it has a child module of that name)",
            "`a_b` is already a name of this module (it has a child module of that name)",
            "`a_b` is already a name of this module (the library has a child module of that name)",
            "`a_b` is already a name of this module (the library has a child module of that name)",
            "`F.A.K` is an item and no module: this `use` line is given as one that brings a module (`LeafForm::Module`). To bring the item, give it as `LeafForm::Item`"
            "`F.A.K` is an item and no module: this `use` line is given as one that brings a module (`LeafForm::Module`). To bring the item, give it as `LeafForm::Item`",
            "`F.Code` is a module, and no item has that path: this `use` line is given as one that brings an item (`LeafForm::Item`). To bring the module, give it as `LeafForm::Module`",
            "`F.Laws.K` is a module, and `F.Laws` has no item of that name: this `use` line is given as one that brings an item (`LeafForm::Item`). To bring the module, give it as `LeafForm::Module`",
            "`F.Lib.Dec` is a module, and a name in a list is an item: a module is brought by a line of its own. Write `use F.Lib.Dec`",
            "`F.Lib.Only` is a module, and a name in a list is an item: a module is brought by a line of its own. Write `use F.Lib.Only`",
            "`F.Lib.Only` is a module, and a name in a list is an item: a module is brought by a line of its own. Write `use F.Lib.Only`",
            "`K.routine`: data type `K` has no constructor `routine`",
            "`L.M.D`: no module, record or data type `L.M` is in scope; if `L.M` is a module, or a record or data type in one, its whole path can stand in a term only if a `use` line of this file names the module: add `use L.M`, and write `M.D` or the path as it stands",
            "`omega` builds its proofs from theorems that come with the native extension `nat`, and this call does not have them; if `nat` is on, add `from Prim.Native.Nat.Arith use arith`",
            "`package.«package».Nope.y`: no module is found by the path `«package».Nope`: behind `package.` this text names only the modules that its import lines name",
            "`Prim.Axiom.Lem`: module `Prim` has no `Axiom` that can be named from here",
            "`S.Far.T` is no module: `use a.b` brings a module, and anything else is brought by `from a use b`. Write `from package.S.Far use T`",
            "`S.Far.T`: no module that this path begins with is at hand for the term",
            "`S.Far` is a module, and a name in a list is an item: a module is brought by a line of its own. Write `use package.S.Far`",
            "`S.Root.Near.N.n` is no module: `use a.b` brings a module, and anything else is brought by `from a use b`. Write `from S.Root.Near use N.n`",
            "`S.Root.Near.N` is no module: `use a.b` brings a module, and anything else is brought by `from a use b`. Write `from S.Root.Near use N`",
            "`S.Root.Near` is a module, and a name in a list is an item: a module is brought by a line of its own. Write `use S.Root.Near`",
            "`t` is not in scope: add `from S.Far use t`, or add `t` to a list of names from `S.Far` that is there",
            "`⟦◌⟧` is syntax that module `«package».Syn` exports, not a term: it cannot be named by itself, passed or applied in part; write it around a body, and to pass it as a function write a λ whose body uses it",
            "a field goes",
            "a field turns private",
            "a member goes",
            "a name goes",
            "a name such as `_` is how antt shows",
            "a name turns private",
            "a__b.routine",
            "a_b",
            "a_b.ab",
            "a_b.routine",
            "alias",
            "another field's type turns",
            "another name comes",
            "antt-project.json",
            "as-item",
            "as-item",
            "as-module",
            "a◌b : Type 1 → Type 1\na x b = x\n\nopen a_b.M use f\n",
            "a◌b : Type 1 → Type 1\na x b = x\n\nt : Type 1\nt = a_b.M\n",
            "child",
            "comes",
            "count_0.routine",
            "count_0.x",
            "data_x.routine",
            "F",
            "F",
            "F.A.K",
            "F.Advised",
            "F.AdvisedForAPath",
            "F.AFileIsLent",
            "F.AFileIsNotLent",
            "F.AGlob",
            "F.AGlobBehindPackage",
            "F.AMemberInBraces",
            "F.AMemberWithNoBraces",
            "F.AMemberWithNoBraces",
            "F.AModuleInBraces",
            "F.AnItemWithNoBraces",
            "F.AnItemWithNoBraces",
            "F.APrivateModule",
            "F.APrivateRow",
            "F.AWord",
            "F.BelowPrim",
            "F.BelowPrimUnnamed",
            "F.Brings",
            "F.Brings",
            "F.Code",
            "F.Declares",
            "F.Declares",
            "F.Declares",
            "F.Declares",
            "F.DigitEscaped",
            "F.EscapedMember",
            "F.GlobBehindABadLeaf",
            "F.GlobBehindABadLeaf",
            "F.GlobOfAnOwnChild",
            "F.GlobOfAnOwnChild.kid",
            "F.GlobUnstated",
            "F.Laws.K",
            "F.LeafMember",
            "F.LeafOfTheModule",
            "F.Lent",
            "F.LikeAListedName",
            "F.LikeAType",
            "F.Member",
            "F.MixedAfter",
            "F.MixedBefore",
            "F.Module",
            "F.ModuleWord",
            "F.ModuleWordAs",
            "F.NamedBefore",
            "F.NamedBefore",
            "F.NamedLikeItsModule",
            "F.NoKit",
            "F.NoLibrary",
            "F.NoLibraryBehindPackage",
            "F.NoModLine",
            "F.NoModule",
            "F.NoModule",
            "F.NoModuleAlone",
            "F.NoName",
            "F.NotLent",
            "F.OwnPlain",
            "F.Parent",
            "F.Parent",
            "F.PastALineUnstated",
            "F.Private",
            "F.PrivateAlias",
            "F.PrivateChild",
            "F.PrivateItem",
            "F.RootedAModuleInBraces",
            "F.RootedAModuleInBraces",
            "F.RootedItemWithNoBraces",
            "F.RootedItemWithNoBraces",
            "F.SyntaxOfNoLibrary",
            "F.SyntaxOfNoLibrary",
            "F.SyntaxPastALine",
            "F.SyntaxPastAnOwnChild",
            "F.SyntaxRenamed",
            "F.T",
            "F.TheItemThenItsModule",
            "F.TheModulesNameBehindBoth",
            "F.TheModuleThenItsItem",
            "F.ThroughARefusedLeaf",
            "F.ThroughARefusedLeaf",
            "F.ThroughARefusedPrivateLeaf",
            "F.ThroughARefusedPrivateLeaf",
            "F.Two",
            "F.TwoHoles",
            "F.UnderAModulesName",
            "F.UnstatedNotAtHand",
            "F.V",
            "F.WholePathInATerm",
            "from S.Own use t\nuse S.Own as H\nfrom H.Deep use t as deep\n",
            "from S.Syn use syntax ⟦◌⟧\nfrom S.Far use T\n\nx : Type 1\nx = ⟦lent S.Far⟧\n\ny : Type 0\ny = T\n",
            "from S.Syn use syntax ⟦◌⟧\nuse S.Far\n\nx : Type 1\nx = ⟦lent S.Far⟧\n",
            "goes",
            "idle",
            "K",
            "K",
            "K",
            "K",
            "Kk",
            "Kk",
            "mid/antt-project.json",
            "module `_` has no `_` that can be named from here",
            "module `_`: `_` has an empty segment",
            "module `_`: `_` is not a module name",
            "module `_`: an empty module name",
            "module `F.OwnPlain`: import cycle: F.OwnPlain → F.OwnPlain",
            "module `F.Shy` has no `K` that can be named from here: it is private to",
            "module `KidSyn`: this import brings syntax, which only a plug-in's module exports, and no plug-in is registered for `KidSyn` here",
            "module `Nope.M`: not found",
            "module `S.Bad`: has errors (module `S.Nowhere`: the plug-in makes no `S.Nowhere`",
            "module `S.BadInPrivate`: has errors (module `S.Nowhere`: the plug-in makes no `S.Nowhere`",
            "module `S.Far` has no `nope` that can be named from here",
            "module `S.Far` has no `nope` that can be named from here",
            "module `S.Nope`: the plug-in makes no `S.Nope`",
            "module `S.Nope`: the plug-in makes no `S.Nope`",
            "module `S.Root.Hid`: is private to `S.Root` and the modules below it",
            "module `S.Root.Hid`: is private to `S.Root` and the modules below it: to be named from `F.PrivateChild` it wants `pub mod Hid` in `S.Root`",
            "module `S.Root.Mixed` has no `W` that can be named from here: it is private to `S.Root.Mixed` and the modules below it",
            "module `S.Root` has no `Mixed` that can be named from here",
            "module `S.Root` has no `Own` that can be named from here: it is private to `S.Root` and the modules below it",
            "module `S.Root` has no `Own` that can be named from here: it is private to `S.Root` and the modules below it",
            "N",
            "N",
            "N",
            "N",
            "N",
            "n",
            "n",
            "n",
            "n",
            "one",
            "p",
            "P.A.Rec",
            "P.FineAlias",
            "P.FineLoose",
            "P.Pass",
            "P.PassD",
            "P.PassD",
            "package.F.OwnPlain",
            "package.Nope.M.{x}",
            "package.S.Far.*",
            "package.S.Far.{nope}",
            "package.S.Nope",
            "package.S.Nope.{x}",
            "package.S.Root.Hid.{H}",
            "package.S.Root.Mixed.{W}",
            "package.S.Root.Own.{O}",
            "pick a_b.routine",
            "Prim.Axiom.Lem",
            "private",
            "pub data N : Type 0 where\n  n : N\n",
            "pub from F.P.G use *\n",
            "pub from F.P.H use *\n",
            "pub from P.Hid use secret, ℕ, suc, zero\npub from P.A use shut\n",
            "pub t : F.P.Kk\nt = F.P.Kk.y\n",
            "pub t : Type 0\nt = F.P.Kk.Kk\n",
            "pub t : Type 1\nt = Type 0\n\nhid : Type 1\nhid = Type 0\n",
            "pub use F.P.G as Kk\n",
            "Q.G6",
            "record { openf = P.A.red; privf = P.A.red }",
            "S.D2",
            "S.Far.*",
            "S.Fine1",
            "S.Open",
            "S.Root.Near.n",
            "Same",
            "Same",
            "Same",
            "same",
            "Same.other",
            "Same.same",
            "Same.same",
            "T",
            "T",
            "t",
            "t",
            "the glob of `S.Far` is refused: a glob can stand only in the header of an antt file",
            "the glob of `S.Far` is refused: a glob can stand only in the header of an antt file",
            "top/antt-project.json",
            "turns-private",
            "Type 0",
            "Type 0",
            "Type 0",
            "Type 0",
            "Type 0",
            "Type 0",
            "Type 0",
            "Type 0",
            "Type 0",
            "Type 0",
            "Type 0",
            "Type 0",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 1",
            "Type 2",
            "unfoldable pub from P.Hid use loose\npub from P.Hid use ℕ, suc, zero\n",
            "use P.Hid as H\n\nabbrev pub n : Type 0\nn = H.ℕ\n",
            "use Y.Hid as H\n\nhid2 : Type 1\nhid2 = Type 0\n\npub open2 : Type 1\nopen2 = Type 0\n",
            "W",
            "x",
            "Y.Syn",
            "Z.x",
            "{name}: {said}"
            "{name}: {said}"
            "{name}: {said}"
            "{n}: {private}"
            "{when}\nattacks that were ACCEPTED: {:#?}\ncontrols that were refused: {:#?}\nattacks that were not tried, being refused for something else: {:#?}",
            "{when}\n{attacks} attacks, {controls} controls"
            "⟦lent S.Far⟧",
            "⟦lent S.Far⟧",
            "⟦Type 0⟧",
            "⟦Type 0⟧",
            "⟦Type 0⟧",
            "⟪Type 0⟫",
            && REFUSALS_OF_A_PATH.iter().any(|r| shape.starts_with(r))
            && shape.contains(ITS_REASON);
            &[
            &[
            &[
            &["!S.Far.{T, t}", "S.Far.{U}"],
            &["!S.Root.Near.*", "S.Root.Near.{N}"],
            &["count_0"],
            &["count_0"],
            &["F.A", "F.Code"],
            &["F.Code", "F.A"],
            &["F.Code", "F.A"],
            &["F.Code", "F.A"],
            &["F.Code", "F.A"],
            &["F.E", "F.Ecode"],
            &["F.Ecode", "F.E"],
            &["F.Esc", "F.Pick", "F.A"],
            &["F.GlobOfAnOwnChild.kid.*"],
            &["F.Only", "F.Lib"],
            &["KidSyn.{syntax ⟦◌⟧}"],
            &["package.F.E.{a_b}", "package.F.Code as a_b"],
            &["package.Near.{N, n}"],
            &["package.S.Far.T"],
            &["package.S.{Far}"],
            &["Prim.Axiom.{Ac}"],
            &["S.Bad.K.{x}"],
            &["S.BadInPrivate.K.{x}"],
            &["S.Far.{nope}", "S.Far.*"],
            &["S.Root.Near.N"],
            &["S.Root.Near.N.n"],
            &["S.Root.Near.{N.n}", "S.Root.Near.{N}"],
            &["S.Root.Near.{N}", "S.Root.Alias.{T, t}"],
            &["S.Root.Near.{N}"],
            &["S.Root.Same", "S.Root.Same.{Same}"],
            &["S.Root.Same.{Same, same}"],
            &["S.Root.Same.{Same}", "S.Root.Same"],
            &["S.Root.Same.{Same}", "S.Root.Same"],
            &["S.Syn.{syntax ⟦◌⟧ as ⟪◌⟫}"],
            &["S.Syn.{syntax ⟦◌⟧}", "S.Far.{T}"],
            &["S.Syn.{syntax ⟦◌⟧}"],
            &["S.Syn.{syntax ⟦◌⟧}"],
            &["S.Syn.{syntax ⟦◌⟧}"],
            &[(
            &[("", "S.Own", "H"), ("pub", "S.Own", "H")],
            &[("a_b", "")],
            &[("a_b", "")],
            &[("as-module", "F.Code", "a_b")],
            &[("as-module", "F.Code", "a_b")],
            &[("count_0 as Z", &[])],
            &[("count_0", &[])],
            &[("F.A", &["k as a_b_c"]), ("F.Code as a_b_c", &[])],
            &[("F.ByAlias", "")],
            &[("F.ByChild", "module `S.Root.Near`: is private to")],
            &[("F.Code as a__b", &[]), ("F.A", &["K"])],
            &[("F.Code as a_b_c", &[]), ("F.A", &["k as a_b_c"])],
            &[("F.Code as count_0", &[]), ("F.A", &["K"])],
            &[("F.Code as data_x", &[]), ("F.A", &["K"])],
            &[("F.E", &["a_b"]), ("F.Ecode as a_b", &[])],
            &[("F.Ecode as a_b", &[]), ("F.E", &["a_b"])],
            &[("F.Esc", &["a_b"]), ("F.Pick", &["pick"]), ("F.A", &["one"])],
            &[("F.Only", &[]), ("F.Lib", &["Only"])],
            &[("F.Q", &["RR.T.x"])],
            &[("F.X", &["DD.p"])],
            &[("own", "private"), ("ownabs", "abstract")],
            &[("own", own), ("ownabs", ownabs)],
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            &[],
            &FIELD,
            &FIELD,
            &FIELD,
            &format!("F.D.Private{n}"),
            &format!("F.R.Means{n}"),
            &imports("F.Q"),
            &imports("F.X"),
            &LATE
            &mut self.attacks
            &mut self.controls
            &NAMES,
            &NAMES,
            &NAMES,
            &NAMES,
            &no_item,
            &no_item,
            &no_item,
            &self.attacks_accepted,
            &self.attacks_not_tried,
            &self.controls_refused,
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            ("as-module", "F.Lib.K", ""),
            ("as-module", "F.Lib.K", ""),
            ("built", String::new(), None),
            ("Fine", "from P.A use Col, mk\nx : Col\nx = mk.openf\n"),
            ("Fine", "from P.Pass use secret\n"),
            ("Fine", "from P.PassD use shut, wide\n"),
            ("Fine", "from R.FineRow use t\n"),
            ("Fine", "from R.M.Open use t\n"),
            ("Fine1", "from R.W use Col, shut\nx : Col\nx = shut\n"),
            ("item", data.clone(), None),
            ("M1", "from P.A use hid\n"),
            ("M1", "from P.Hid use secret\n"),
            ("M1", "from P.PassD use secret\n"),
            ("M1", "from R.M.Own use t\n"),
            ("M2", "use P.A\nfrom P.A use Col\nx : Col\nx = A.hid\n"),
            ("M2", "use P.Hid as H\nx : Type 0\nx = H.ℕ\n"),
            ("M2", "use R.M.Own\nx : Type 1\nx = Own.t\n"),
            ("M3", "from P use Hid.Deep.t\n"),
            ("M3", "from P.PassD use own\n"),
            ("M3", "from P.SD use hid\n"),
            ("M3", "from R.M.Kid.O use t\n"),
            ("M4", "from P.A use PrivT, pc\n"),
            ("M4", "from Q.L use secret\n"),
            ("M5", "from P.A use Col, mk\nx : Col\nx = mk.privf\n"),
            ("M5", "from P.PassD.BB use t\n"),
            ("M5", "from P.X.H use secret\n"),
            ("M6", "use P.PassD as D\nx : Type 1\nx = D.BB.t\n"),
            ("M6", "use P.XD\nx : Type 0\nx = XD.H.ℕ\n"),
            ("M7", "use P.PassD as D\nx : Type 1\nx = D.own\n"),
            ("M9", "from P.A use secret\n"),
            ("P.A.Fine", "from P.A use hid\n"),
            ("P.AEvil", "from P.A use hid\n"),
            ("P.B", "from P.A use hid\n"),
            ("P.Fine", "from P.Hid use secret\n"),
            ("P.Hid.Fine", "from P.Hid use secret\n"),
            ("PEvil", "from P.Hid use secret\n"),
            ("pub as-module", "F.Lib.K", ""),
            ("pub as-module", "F.Lib.K", ""),
            ("row", format!("pub use F.O as {stem}\n"), None),
            ("Z1", "from R.FineMod.In use t\n"),
            ("Z1", "from R.W use shut.@where.g\n"),
            ("Z2", "from R.FineMod use In\n"),
            (&Came::Written, &Some(ToBring::AnItem))
            (&leaf.came, &leaf.to_bring),
            (&None, &Came::AsData, &Some(ToBring::AModule), true)
            (false, false) => self.attacks_not_tried.push(format!("{name}: {wrong}")),
            (false, false) if of_a_path || refusals.any(|r| shape.starts_with(r)) => {}
            (false, true) => self.attacks_accepted.push(name.into()),
            (imports.iter())
            (leaf.taken_from.0.whole(), leaf.name.whole()),
            (opts.cache, opts.allow_holes) = (Some(Cache { dir, threads: 0 }), true);
            (path.0.whole(), path.0.spelled(), &*write.path),
            (self.mods.iter())
            (Some("F.A"), Some("F.A.K"))
            (Some("F.Lib"), "F.Lib")
            (Some("F.Only"), "F.Lib.Only", "F.Lib.Only")
            (Span::new(from, text.len()), !tree.starts_with('!'))
            (table.0.whole(), table.0.spelled()),
            (true, false) => self.controls_refused.push(format!("{name}: {wrong}")),
            (true, true) => {}
            (write, &leaf.came, &leaf.to_bring, leaf.public),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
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
            )],
            ..self
            ..self
            .and_then(|n| n.strip_prefix('P'))
            .collect()
            .collect();
            .expect("antt fills only modules of this tree");
            .expect("it is refused");
            .find(|m| m.name == name)
            .is_some_and(|number| !number.is_empty() && number.bytes().all(|b| b.is_ascii_digit()));
            .is_some_and(|n| n.starts_with("Fine"));
            .iter()
            .map(|(k, part)| if k % 2 == 1 { "_" } else { part })
            .map(|m| {
            .mods
            .next()
            .or_else(|| listing.decls.iter().find_map(|d| d.errors.first()))
            .rsplit('.')
            .starts_with("module `F.X.DD` has no `p` that can be named from here: it is private"),
            // (a `pub` row of the child may be passed on)
            // (a pair whose name needs an escape; `routine` is a constructor of the type, and a definition of the module's that computes to the other one)
            // (else the child that comes is the first, and the file states no children)
            // (the resolver behind the plug-ins has it: [`over`])
            // (with no type: a module that hands antt no term, as a file in which no function has a clause)
            ]
            ],
            ],
            ],
            ],
            ],
            _ => String::new(),
            accepted(&held, name, false, &before);
            accepted(&held, reader, false, &format!("after, {}", said(way)));
            all.iter().all(|names| names.is_empty()),
            all[0],
            all[1],
            all[2]
            applied: Default::default(),
            assert_eq!(
            assert_eq!(
            assert_eq!(*says, given);
            assert_ne!(told[0], told[1], "PREMISE: scene {scene}");
            at: Span::default(),
            attacks > 0 && controls > 0,
            built(
            built("P.SD2", &[], &[("unfoldable pub", "P.A.shut", "")], &[]),
            built("P.XD", &[], &[("pub", "P.Hid", "H")], &[]),
            built("Q.I", &["P.Hid"], &[], &[]),
            built("Q.L", &[], &[("pub", "P.Hid.secret", "")], &[]),
            built("R.L1", &[], &[("pub", "R.W.shut.@where.g", "g2")], &[]),
            built("R.L2", &[], &[("pub", "R.W.shut.@unfolding", "body")], &[]),
            built,
            check(Files::memory(&[]), vec![world(lib)], roots.clone(), cache)
            check(Files::memory(files), trees.to_vec(), roots.clone(), cache)
            children_stated: true,
            control(&dir.0);
            control(&dir.0);
            control(&disk.0.0.join("cache"));
            disk.check(library, strings(&roots), s_trees(own_is_pub), way)
            e.message.finding(),
            else {
            false => &masked,
            false => ("", "pub", "private", "abstract"),
            false => ghost(name, &[tree], "", ""),
            FAR,
            FAR,
            FAR,
            FAR,
            FAR.replace("  u : U", "  u2 : U"),
            FAR.replace("\n\npub data U : Type 0 where\n  u : U", ""),
            FAR.replace("pub data U", "data U"),
            file("R.M", &format!("pub mod Kid\npub mod Open\n{own}\n")),
            file("R.M.Open", TT),
            file("R.M.Own", TT),
            file("S.Bad", "pub use S.Nowhere as K\n"),
            file("S.BadInPrivate", "use S.Nowhere as K\n"),
            file("S.Root", root),
            Files::Memory(files) => Box::new(MemoryModules(Map::from_iter(files))),
            Files::Project(project, own) => Box::new(ProjectModules::new(project, own)),
            for (app, top) in APP.into_iter().zip(TOP) {
            for cached in [false, true] {
            for cached in [false, true] {
            for from_the_cache in [false, true] {
            for public in [true, false] {
            for root in &roots {
            for root in &roots {
            for root in &roots {
            for root in &roots {
            form: match () {
            format!("{:?}", p.decls.iter().map(|d| &d.goals).collect::<Vec<_>>())
            format!("{FAR}\ndata Z : Type 0 where\n  z : Z\n"),
            format!("{NEAR}\npub data Unit : Type 0 where\n  it : Unit\n"),
            from += n.len() + 1;
            g.clause(Lhs::Alias, body, Vec::new(), names.span(f));
            g.clause(Lhs::Alias, body, Vec::new(), names.span(f));
            ghost("F.ByAlias", &["S.Root.Alias.{T}"], "Type 0", "T"),
            ghost("F.ByChild", &["S.Root.Near.{N, n}"], "N", "n"),
            ghost("F.ByLibrary", &["L.M.{D, d}"], "D", "d"),
            held.hold(m.name.clone(), text.as_str(), None);
            holds(&held, row, &said(way));
            hosted("package.Behind", "package.«package».Nope.y"),
            identity,
            if marks.contains("abstract") {
            if marks.contains("private") {
            if marks.contains("unfoldable") {
            if p.contains("F.P.") {
            if ty.is_empty() {
            imports: strings(imports),
            imports: Vec::new(),
            instead: ToBringTheModule::Write { write, .. },
            keeps_its_imports: false,
            let (kept, fresh) = (TempDir::new(&tag), TempDir::new(&format!("{tag}-cold")));
            let (roots, opts) = (strings(&["F.Face"]), CheckOptions::on(stack));
            let (roots, opts) = (strings(&["F.G"]), CheckOptions::on(stack));
            let (t0, b0) = (2, 2 + ty.len() + 1);
            let (text, places) = ghost_text(trees, ty, body);
            let (warm, cold) = (run(after, &kept.0), run(after, &fresh.0));
            let at = Span::new(b0, b0 + body.len());
            let at = Span::new(from, from + n.len());
            let body = g.universe(Level::num(0), at);
            let body = match body.strip_prefix("= ").and_then(|it| it.rsplit_once('.')) {
            let c = check_modules(&roots, &mut over(inner, trees), opts).expect("it opens");
            let c = check_modules(&roots, &mut over(inner, vec![tree]), opts).expect("it opens");
            let c = check_modules(&roots, &mut over(inner, vec![tree]), opts).expect("it opens");
            let c = check_with(&text, &module, &mut resolve, CheckOptions::on(stack));
            let cache = Some((dir.0.clone(), way));
            let cache = Some((dir.0.clone(), way));
            let cache = Some((dir.0.clone(), way));
            let dir = TempDir::new(&format!("leads-{tag}-{}-{}", way.0, way.1));
            let dir = TempDir::new(&format!("leaf-{tag}-{}-{}", way.0, way.1));
            let e = face.stopped.as_ref().expect("it stopped");
            let e = g.stopped.as_ref().expect("it stopped");
            let f = names.name(&super::nm("x"), Span::new(0, 1))?;
            let f = names.name(&super::nm(n), at)?;
            let face = (c.modules.iter().find(|m| m.name == "F.Face")).expect("it is reported");
            let Finding::EndsAtAModule {
            let Finding::UnderAChildsName { given: says, .. } = &**finding else {
            let from = text.len();
            let g = (c.modules.iter().find(|m| m.name == "F.G")).expect("it is reported");
            let held = check(Files::memory(&[]), vec![world(row.0)], roots.clone(), cache);
            let held = run("top", TOP, false);
            let held = run("top", TOP, true);
            let held = run(&after);
            let held = run(&before);
            let held = run(after);
            let held = run(after);
            let held = run(before);
            let inner: Box<Resolve<'_>> = Box::new(MemoryModules(Map::default()));
            let inner: Box<Resolve<'_>> = Box::new(MemoryModules(Map::default()));
            let inner: Box<Resolve<'_>> = Box::new(MemoryModules(Map::default()));
            let kept = TempDir::new(&format!("given-{scene}-{}-{}", way.0, way.1));
            let lines = MODULES.map(|module| ImportLine {
            let made = |(name, tree): &(&str, &str)| ghost(name, &[tree], "", "");
            let mut g = m.builder().group(&[], &[]);
            let mut g = m.builder().group(&[], &[]);
            let mut mods = vec![text("F.P", p), text("F.Z", z)];
            let mut opts = CheckOptions::on(stack);
            let mut outcome = Outcome {
            let mut outcome = Outcome {
            let mut resolve = over(Box::new(MemoryModules(Map::default())), trees);
            let mut resolve = over(Box::new(MemoryModules(Map::default())), vec![p()]);
            let mut s = specs(root);
            let opened = Entry::open(host, &lines, &mut resolve, CheckOptions::on(stack));
            let opened = opened.unwrap_or_else(|_| panic!("the session opens"));
            let p = c.module("F.P").expect("reported");
            let p = dir.0.join(rel);
            let roots = readers().tried.clone();
            let roots = strings(&["F.P"]);
            let run = |far: &str, dir: &PathBuf| {
            let run = |near: &str| {
            let run = |root: &str| {
            let run = |with_it: bool, dir: &TempDir| {
            let scope = GuestScope {
            let Some(Matter::Scope(finding)) = e.message.matter() else {
            let Some(Matter::Scope(finding)) = e.message.matter() else {
            let tag = format!(
            let told = [false, true, false, true].map(|with_it| {
            let ty = g.universe(Level::num(1), at);
            let ty = m.term(&mut names, &mut g, Span::new(t0, t0 + ty.len()), &scope)?;
            let when = format!("{tag}: after, {}", said(way));
            m.submit(&names, &g.function(f, ty).expect("closes"));
            m.submit(&names, &g.function(f, ty).expect("closes"));
            made,
            Made::Built(_, _, decls) => format!("{decls:?}"),
            Made::Built(imports, uses, decls) => Some(BuiltModule {
            Made::Ghost(trees, ty, body) => {
            Made::Nothing => return Err(none()),
            Made::Text(_) => None,
            match wrong {
            mods.extend(with_it.then(|| text(&format!("F.P.{child}"), "")));
            mods: std::iter::once(node(root)).chain(below).collect(),
            MODULES.map(|module| match opened.import(module).expect("a line") {
            name: name.into(),
            NEAR.replace("  n : N", "  m : N"),
            NEAR.replace("pub data", "data"),
            None,
            opts.cache = Some(Cache { dir, threads });
            opts.session_wanted = session_wanted;
            outcome.end(&format!("after, round {round}, {}", said(way)));
            outcome.end(&format!("after, round {round}, {}", said(way)));
            outcome.note_held(&held, &APP);
            outcome.note_held(&held, &roots);
            outcome.note_held(&held, &TOP);
            panic!("no matter: {}", e.words())
            panic!("no matter: {}", e.words())
            panic!("no matter: {}", e.words())
            panic!("{finding:?}")
            panic!("{finding:?}")
            panic!("{finding:?}")
            path,
            path: path.to_string(),
            private.starts_with("module `F.X.DD` has no `p` that can be named from here"),
            project.libraries.push(Library {
            public: false,
            public: marks.contains("pub"),
            public: true,
            r#"{"name": "all", "mounts": {"app": "app", "mid": "mid", "top": "top"}}"#,
            r#"{"name": "mid", "src": ".", "mounts": {"app": "../app"}}"#,
            r#"{"name": "top", "src": ".", "mounts": {"app": "../app"}}"#,
            REC,
            REC,
            REC,
            REC.replace("pub f : Type 1", "f : Type 1"),
            REC.replace("pub f : Type 1", "pub f2 : Type 1"),
            REC.replace("pub g : Type 1", "pub g : Type 0"),
            rename: (!rename.is_empty()).then(|| super::nm(rename)),
            return match cx.exports(module) {
            return Ok(());
            ROOT,
            ROOT,
            ROOT,
            ROOT,
            ROOT.replace("pub mod Near", "mod Near"),
            ROOT.replace("pub use S.Far as Alias", "pub mod Alias"),
            ROOT.replace("pub use S.Far as Alias", "pub use S.Root.Near as Alias"),
            ROOT.replace("use S.Other as Own", "use S.Other as Idle"),
            root: root.into(),
            s.at("S.Far").made = Made::Text(far.into());
            said.contains("the plug-in makes no `Y.E`"),
            said.starts_with(begins) && said.is_empty() == begins.is_empty(),
            said.starts_with(begins) && said.is_empty() == begins.is_empty(),
            self.note(name.as_ref(), &of(held, name.as_ref()).1);
            Some("module `S.Root.Near` has no `n` that can be named from here"),
            Some("module `S.Root.Near` has no `N` that can be named from here: it is private to"),
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::iter::once(first).chain(more.iter().copied()).collect()
            super::tree::write(&p, text).unwrap();
            syntax: match name.ends_with("Syn") {
            table,
            TAKES,
            text(
            text(
            text(
            text(
            text(
            text(
            text(
            text(
            text(
            text(
            text(
            text("F.A", "pub data K : Type 0 where\n  k : K\n"),
            text("F.A", "pub data K : Type 0 where\n  k : K\n"),
            text("F.Code", "abbrev pub free : Type 1\nfree = Type 0\n"),
            text("F.Code", "from F.A use K, k\n\npub routine : K\nroutine = k\n"),
            text("F.D", "abbrev p : Type 1\np = Type 0\n"),
            text("F.D", "abbrev p : Type 1\np = Type 0\n"),
            text("F.Deep", "pub use F.Lib\n"),
            text("F.E", "pub data a_b : Type 0 where\n  ab : a_b\n"),
            text("F.E", "pub data a_b : Type 0 where\n  ab : a_b\n"),
            text("F.Esc", "pub from F.E use a_b, ab\npub use F.Ecode as a_b\n"),
            text("F.Extra", "from F.A use K, k\n\npub extra : K\nextra = k\n"),
            text("F.M", "abbrev pub x : Type 2\nx = Type 1\n"),
            text("F.More", "from F.A use K, k\n\npub more : K\nmore = k\n"),
            text("F.Only", "from F.A use K, k\n\npub lone : K\nlone = k\n"),
            text("F.P", "from F.Q use w2\npub u : w2\nu = ?\n"),
            text("F.P", "pub record T : Type 1 where\n  pub x : Type 0\n"),
            text("F.Q", "pub use F.R as RR\n"),
            text("F.Q", Q),
            text("F.R", "from F.P use T\npub use F.M as T\n"),
            text("F.Shy", "from F.A use K\npub use F.Code as K\n"),
            text("F.X", "pub use F.D as DD\n"),
            text("F.X", "pub use F.D as DD\n"),
            text("P.S", "pub from P.A use hid\n"),
            text("P.S2", "unfoldable pub from P.A use shut\n"),
            text("P.X", "pub use P.Hid as H\n"),
            text("package.Code", "pub routine : Type 1\nroutine = Type 0\n"),
            text("package.Syn", ""),
            text("R.A1", "pub use R.A1.In as J\n"),
            text("R.A2", "pub mod In\npub from R.A2 use In\n"),
            text("R.FineMod", "pub mod In\n"),
            text("R.FineRow", "mod In\npub from R.FineRow.In use t\n"),
            text("S.Other", "pub data O : Type 0 where\n  o : O\n"),
            text("S.Root.Alias", "pub data T : Type 0 where\n  other : T\n"),
            text("S.Root.Hid", "pub data H : Type 0 where\n  h : H\n"),
            text("S.Root.Near", "pub data N : Type 0 where\n  n : N\n"),
            text("S.Syn", ""),
            text.push(' ');
            text.push_str(tree.trim_start_matches('!'));
            tried: Vec::new(),
            true => ("pub", "unfoldable pub", "", "abstract unfoldable"),
            true => ghost(name, &[tree], "Type 1", "Type 0"),
            true => masked.trim_start_matches(HAS_ERRORS),
            unfoldable: marks.contains("unfoldable"),
            unreachable!("`built` makes a `Made::Built`")
            unreachable!("only `Built` and `Ghost` modules are filled")
            use crate::matter::Matter;
            use crate::matter::Matter;
            use crate::matter::scope::Finding;
            use crate::matter::scope::{Finding, ToBringTheModule};
            uses,
            uses: Vec::new(),
            vec![
            vec![
            vec![
            vec![Tree::new("F", mods)]
            write(rel, text);
            wrong(&c.stopped, &c.decls)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } = &**finding
            })
            })
            }),
            });
            });
            });
            },
            },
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
        "D2",
        "F",
        "F",
        "F",
        "F",
        "F",
        "F",
        "F",
        "F.a_b.x",
        "F.Hosted",
        "F.U",
        "F1",
        "F10",
        "F2",
        "F3",
        "F4",
        "F6",
        "F7",
        "F8",
        "F9",
        "Fine1",
        "Fine2",
        "Fine2",
        "Fine3",
        "Fine6",
        "Fine7",
        "from P.A use Col, IsRed, shut\nx : (f : Col → Col) (e : (c : Col) (i : 𝕀) → Col [ i = 0 ↦ f c | i = 1 ↦ c ]) → IsRed\nx f e = simp (e, shut) refl\n",
        "from P.A use Col, mk, IsRed, lem\nx : Col\nx = mk.openf\n\ny : IsRed\ny = lem\n",
        "from P.A use Col, red, Rec\nx : Rec\nx = record { openf = red; privf = red }\n",
        "from P.A use Col, red, wide\nx : Id Col wide red\nunfolding wide\nx = refl\n",
        "from P.A use Col\nx : Type 0\nx = package.P.A.PrivT\n",
        "from P.A use IsRed, lem\nx : IsRed\nunfolding lem\nx = refl\n",
        "from P.A use IsRed, openrs\nx : IsRed\nx = search openrs\n",
        "from P.A use IsRed, shut\nx : IsRed\nunfolding P.A.shut\nx = refl\n",
        "from P.A use IsRed, shut\nx : IsRed\nunfolding shut\nx = refl\n",
        "from P.A use IsRed, shut\nx : IsRed\nx = unfold shut in refl\n",
        "from P.A use IsRed\nfrom P.A.FineShut use shut\nx : IsRed\nunfolding shut\nx = refl\n",
        "from P.A use IsRed\nfrom P.Pass use shut\nx : IsRed\nunfolding shut\nx = refl\n",
        "from P.A use IsRed\nfrom P.PassD use shut\nx : IsRed\nunfolding shut\nx = refl\n",
        "from P.A use PT, Col, red\nf : PT → Col\nf P.A.PrivT.pc = red\n",
        "from P.FineLoose use loose, ℕ, suc, zero\nx : Id ℕ loose (suc zero)\nunfolding loose\nx = refl\n",
        "from P.Pass use secret, ℕ, suc, zero\nx : Id ℕ secret (suc zero)\nunfolding secret\nx = refl\n",
        "from P.Pass use secret, ℕ, suc\nx : ℕ\nx = suc secret\n",
        "from P.PassD use ownabs\nx : Id (Type 1) ownabs (Type 0)\nunfolding ownabs\nx = refl\n",
        "L",
        "marks",
        "mod-line",
        "module",
        "N1",
        "package",
        "pub data Col : Type 0 where\n  red : Col\n\npub shut : Col\nshut = g\n  where\n    g : Col\n    g = red\n",
        "pub u : Type 1\nu = Type 0\n\nfrom F.P.H ⊥ use k as W\n\npub v : Type 0\nv = W\n";
        "Q5",
        "R.W",
        "rows",
        "S",
        "T1",
        "T2",
        "T5",
        "the attacked plug-in".into()
        "Type 1",
        "use F.Top as a_b\n\nf : Type 1\nf = g\n  where\n    a_b : a_b.T\n    a_b = a_b.tt\n    g : Type 1\n    g = Type 0\n",
        "use P.A\nfrom P.A use Col\nf : Col → Col\nf A.red = P.A.Col.blue\nf P.A.Col.blue = A.red\n",
        "use P.A\nfrom P.A use IsRed\nx : IsRed\nx = search A.hidrs\n",
        "use P.A\nfrom P.A use IsRed\nx : IsRed\nx = search A.privlem\n",
        "use P.A\nfrom P.A use IsRed\nx : IsRed\nx = simp A.privlem refl\n",
        "use P.A\nfrom P.A use PT, Col, red\nf : PT → Col\nf A.pc = red\n",
        "W3",
        "W4",
        "{outside}"
        "{says}"
        "{says}"
        "{says}"
        "{says}"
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
        &["F.Code", "F.A"],
        &[("F.Code as a_b", &[])],
        &[],
        &[],
        &[],
        &[p()],
        &self,
        &self,
        &self.root
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("app/A1.antt", "from S.Own use t\n"),
        ("app/A2.antt", "from S.Fine1 use H\n"),
        ("app/A3.antt", "from S.Fine1 use t\n"),
        ("app/Deep.antt", format!("from S.Own.Deep use t{U}")),
        ("app/Fine.antt", "from S.Fine2 use t\n"),
        ("app/Fine.antt", format!("from S.Open use t{U}")),
        ("app/FineRe.antt", "pub use S.Open as O\n"),
        ("app/Uses.antt", format!("from S.Own use t{U}")),
        ("as-item", "F.Shy.K", "it is private to"),
        ("as-item", "Nope.K", "module `Nope.K`: not found"),
        ("ByALine", "from Y.E use x\n"),
        ("ByAPath", "a : Type 1\na = Y.E.x\n"),
        ("Dec", DECIDES, "", "from F.P use t\n"),
        ("F", "pub t : Type 0\nt = F.P.G.Kk\n", "", ""),
        ("F.AdvisedForAPathTaken", ""),
        ("F.AFileIsLent", ""),
        ("F.AFileIsNotLent", "`S.Far` is not lent"),
        ("F.Alias", ""),
        ("F.AMember", "package.S.Root.Alias.{U.u}"),
        ("F.AMemberInBraces", ""),
        ("F.AtHandByAnImport", ""),
        ("F.AWord", ""),
        ("F.Behind", ""),
        ("F.BehindARow", "package.S.Root.Alias.{U}"),
        ("F.BehindPackage", ""),
        ("F.BelowPrim", ""),
        ("F.BesideAnImport", ""),
        ("F.ByALine", "module `Q.T`: not found"),
        ("F.ByALineWithNoTerm", "module `Q.T`: not found"),
        ("F.Code", "F.Code", None),
        ("F.DigitEscaped", ""),
        ("F.Escaped", ""),
        ("F.EscapedMember", ""),
        ("F.Glob", &*globs[0]),
        ("F.GlobOfAnOwnChild", &*globs[2]),
        ("F.GlobOfAnOwnChild.kid", ""),
        ("F.GlobOfNoModule", &*globs[1]),
        ("F.GlobUnstated", &*globs[0]),
        ("F.Good", "package.S.Far.{T, t}", ""),
        ("F.GoodModule", "package.S.Far", ""),
        ("F.Items", ""),
        ("F.Laws.K", "F.Code", Some("F.Laws")),
        ("F.LeafMember", ""),
        ("F.LeafOfTheModule", ""),
        ("F.Lent", ""),
        ("F.LentSyn", "package.S.Syn.{syntax ⟦◌⟧}", ""),
        ("F.LikeAListedName", ""),
        ("F.Listed", ""),
        ("F.MixedAfter", ""),
        ("F.MixedBefore", ""),
        ("F.ModuleWord", ""),
        ("F.ModuleWordAs", ""),
        ("F.NamedLikeItsModule", ""),
        ("F.NoLibrary", "module `Near.N`: not found"),
        ("F.NoLibraryBehindPackage", "module `Near.N`: not found"),
        ("F.NotLent", "`S.Far` is not lent"),
        ("F.OwnModuleSyn", "package.F.OwnModuleSyn", ""),
        ("F.OwnSyn", "package.F.OwnSyn.{syntax ⟦◌⟧}", ""),
        ("F.OwnUnrootedSyn", "F.OwnUnrootedSyn.{syntax ⟦◌⟧}", ""),
        ("F.Pair", ""),
        ("F.Parent", "module `kid.N`: not found"),
        ("F.Parent.kid", ""),
        ("F.PastALine", ""),
        ("F.PastALineUnstated", ""),
        ("F.Prelude", ""),
        ("F.Qualified", ""),
        ("F.Renamed", ""),
        ("F.Renamed", ""),
        ("F.Straight", "package.S.Far.{U}"),
        ("F.Syntax", ""),
        ("F.SyntaxPastALine", ""),
        ("F.SyntaxPastAnOwnChild", ""),
        ("F.SyntaxPastAnOwnChild.S", ""),
        ("F.SyntaxRenamed", ""),
        ("F.TheItemThenItsModule", ""),
        ("F.TheModule", ""),
        ("F.TheModuleRenamed", ""),
        ("F.TheModulesNameBehindBoth", ""),
        ("F.TheModuleThenItsItem", ""),
        ("F.Through", ""),
        ("F.Twice", "package.S.Far.{T, T}", ""),
        ("F.Two", ""),
        ("F.TwoHoles", ""),
        ("F.U", "t : (a◌b : Type 1) → Type 1\nt a◌b = a_b.M\n"),
        ("F.UnderAModulesName", ""),
        ("F.Unstated", ""),
        ("F.WholePathInATerm", ""),
        ("Host", ["-", "-", "pub", "-"]),
        ("idle", format!("{NEAR}-- nothing\n"), None),
        ("Kk", "pub from F.P.G use *\npub from F.P.H use *\n", KK, ""),
        ("mid/Fine.antt", "from app.FineRe.O use t\n"),
        ("mid/M1.antt", "from app.FineRe.O use hid\n"),
        ("P", ["pub", "pub", "pub", "-"]),
        ("P.A.Evil", ["pub", "pub", "all", "pub"]),
        ("P.A.In.Evil", ["pub", "pub", "all", "all"]),
        ("P.AEvil", ["pub", "pub", "pub", "-"]),
        ("P.Evil", ["pub", "pub", "pub", "-"]),
        ("P.Hid.Evil", ["all", "pub", "pub", "-"]),
        ("PEvil", ["-", "-", "pub", "-"]),
        ("Prim", "pub t : Type 0\nt = Prim.Unit {0}\n", "", ""),
        ("pub as-item", false, true),
        ("pub as-module", true, false),
        ("pub", true, true),
        ("S.Root.Mixed.In", ""),
        ("S.Root.Near.Inside", ""),
        ("top/Fine.antt", "from app.Fine use u\n".to_string()),
        ("top/T1.antt", "from app.Uses use u\n".to_string()),
        ("top/T2.antt", "from app.Deep use u\n".to_string()),
        ("W", LATE, TAKES, ""),
        (c.modules.iter())
        (file("F.G", "mod kid\nfrom F.A use K as kid\n"), false),
        (rows.iter().map(|(name, ..)| of(&c, name).1.clone())).collect::<Vec<_>>()
        (text("F.G", "from F.A use K as kid\n"), true),
        )
        )
        )
        )
        ));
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
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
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
        );
        );
        );
        );
        );
        *(if control {
        *p.at("P.A") = text("P.A", a);
        *p.at("P.PassD") = built(
        *tree.at("F.Face") = built("F.Face", &[], &[("as-item", path, "")], &[]);
        *tree.at("F.Face") = built("F.Face", &[], &[(marks, path, "")], &[]);
        *tree.at("F.Face") = built("F.Face", &[], &lines, &[]);
        ..Default::default()
        ..text(name, t)
        .chain([built("P.Fine", &[], &[("pub", "P.Hid.secret", "")], &[])]);
        .chain(trees.iter().flat_map(|t| t.tried.clone()))
        .collect()
        .collect();
        .collect();
        .map(|(at, _)| crate::plugin::use_tree_at(text, *at, stack));
        .map(|(k, path)| built(&format!("P.D{k}"), &[], &[("pub", path, "")], &[]))
        .map(|(marks, path, rename)| UseLine {
        .map(|tree| {
        .replace("  privf : Col", "  pub privf : Col")
        .replace("\ndata PrivT", "\npub data PrivT")
        .replace("\nhid : Col", "\npub hid : Col")
        .replace("\npub shut : Col", "\nunfoldable pub shut : Col")
        .replace("from P.Hid use secret", "pub from P.Hid use secret");
        .with_lines(&covers, &[]),
        .with_lines(&covers, &[]),
        // (`lent M`: whether the plug-in is lent the table of the module `M`)
        // (a child of the filled module's own that is spelled like the library is nothing nearer)
        // (a child that no `mod` line declares; a private row; a module behind a private `mod` line)
        // (a glob, which only a file's header has)
        // (a leaf that leads into the module itself is read only with a term, where the module lends syntax; of any other module it is refused)
        // (a member goes into the braces with its item; the line that is advised reads back)
        // (a name in braces that ends at a module)
        // (a term that was read is handed no set that neither its lines nor the host's imports name)
        // (and where an earlier leaf has given that module its name)
        // (behind the author's `package.` the advised line has the word)
        // (beside an item that is there and private, the refusal is that of a private name)
        // (it is refused in its turn: the leaf before it first)
        // (it may unfold `shut` only for where it stands, which is no right to pass on)
        // (so under a name that needs an escape)
        // (so under a name that the prelude gives a type)
        // (the child's name, the text of `F.P`, of `F.P.H` and of `F.Z`)
        // (the same for a whole path in the term; the second row adds the advised line, and is accepted)
        // (what a FILE's plug-in is lent has not moved: a module that a line brings, and not one of which a line brings an item)
        // (what is nothing at all, and an item that is private beside a module that is not, are told as ever)
        // `mid` does not declare `S`, and has of it what `app` passes on.
        // `package.` before a tree does not change which module it names: the first name is a library's with the word and without it
        // a form that the path does not end in
        // a glob is refused wherever its module stands, stated or not, before its own module's table is read: only a file's header has one
        // a leaf brings syntax, under a new name too
        // a leaf that comes with a term and is not stated is read if its module is at hand
        // a leaf that is refused in a module is refused to whoever goes through it, `pub` or not
        // a line that a refusal advises begins at a library
        // a line that bears on nobody
        // a module and no item; and what the module has, by a path through it
        // a module that another passes on under a name of its own
        // a module's items, under a new name too, and the module itself
        // a module's name is one atom, whatever its characters would be as an operator's name
        // a name that mixes an escape and a hole may stand beside another leaf's name for a module, in either order, as in a file
        // a plug-in is lent the table of a module that only an item's leaf names, and of no other
        // a private name is not to be had, though the module stands below `F.D`
        // an item may share its characters with another leaf's name for a module, with the marks of an escape or without, in either order
        // an item that a module passes on, and a member behind it: a file's rule on members holds
        // An item that is named like its module; with the module brought too, the two share the spelling as in a file.
        // and the module does not
        // below `Prim` a whole path is read for a built-in module that a leaf names, and for no other
        // D: as data, in lines and in stated imports.
        // I: an import is stated, alone or beside a line.
        // no qualifier comes with an item's line, and a whole path is read for a module that a line names
        // One thing under one name, where the item stands in marks: refused as a plain one is (`crate::scope::takes_the_name`).
        // several trees
        // so too the module's own name, of one segment, with another name and with none
        // the alias comes to mean another module. The reader's one edge, to `S.Root`, stays: the alias is a row of that module's table
        // the alias gives way to a child of its spelling: the leaf leads to another module, which has the name too
        // the child turns private: the leaf's edge is refused
        // the item comes: `k` is of the data type, and `one` of no record of the prelude's
        // the leaves of a term's `use` trees go by the file's rule: behind `a_b.` the item's members come first, then the module's names
        // the module's `x`, and not the field of the private item `T`
        // the module's own children and lines are no scope of its terms'
        // the whole path of the module that a leaf names is read, and leads on through the module's row
        // What a filled module declares, beside a module that a stated line brings and beside a child that is given
        // what a text brings, beside a child that is given
        // what is private: the module stands outside
        // X: a text writes the word. In `X2` and `X3` two lines spell one module in two ways.
        // Y: a line goes through a name that another line brings, written above it or below it.
        [
        [
        [] => format!("!{module}"),
        ] {
        ])
        ]);
        ]);
        ]);
        ])],
        ])],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ];
        ];
        ];
        _ => format!("!{module}.{{{}}}", items.join(", ")),
        accepted(&held, "F.Fine", true, &format!("after, {}", said(way)));
        also,
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!wrong.contains("internal error"), "{name}: {wrong}");
        assert!(said.starts_with("`a_b.M` is a module"), "{name}: {said}");
        assert!(wrong.contains(says), "{marks} {path}: {wrong}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(given, expected, "{host}: {MODULES:?}");
        assert_eq!(goals(with_it, &kept), fresh, "with the child: {with_it}");
        assert_eq!(got, [module, item], "{marks} {when}: {held:?}");
        assert_eq!(of(&held, "F.Module").1, "", "{lines:?}");
        assert_eq!(of(&held, &format!("F.R.Means{n}")).1, "", "{n}");
        assert_eq!(of(&held, &module.name).1, says, "{}", module.name);
        assert_eq!(of(held, "F.Face").1, "", "{marks} {when}");
        built(
        built(
        built(
        built(
        built("F.Parent", &[], &[], &[("a_b", "")]),
        built("F.Parent", &[], &[], &[("a_b", "")]),
        built("P.Fine", &["P.Hid"], &[("", "P.Hid", "H")], &[]),
        built("P.I1", &["P.A.In"], &[], &[]),
        built("P.I2", &["P.Hid"], &[("pub", "P.Hid", "H")], &[]),
        built("P.I3", &["P.A.In"], &[("", "P.A.In.t", "")], &[]),
        built("P.I4", &["P.A"], &[("", "P.A.hid", "")], &[]),
        built("Q.I1", &["P.Hid"], &[], &[]),
        built("Q.I2", &["P.Hid.Deep"], &[], &[]),
        built("Q.L1", &[], &[("pub", "P.Hid.secret", "")], &[]),
        built("Q.L2", &[], &[("pub", "P.A.hid", "")], &[]),
        built("Q.L3", &[], &[("", "P.Hid.Deep.t", "")], &[]),
        built("S.D1", &[], &[("pub", "S.Own", "")], &[]),
        built("S.D3", &["S.Own"], &[("pub", "S.Own", "H")], &[]),
        built("S.D5", &[], &[("", "S.Open.hid", "")], &[]),
        built("S.D6", &["S.Open.In"], &[], &[]),
        built("S.D7", &[], &[("", "S.Open.In.t", "")], &[]),
        built("S.Fine2", &["S.Own"], &[("pub", "S.Own.t", "")], &[]),
        built("S2.Fine", &["S.Open"], &[("pub", "S.Open.t", "")], &[]),
        built("S2.I", &["S.Own"], &[], &[]),
        built("S2.L", &[], &[("pub", "S.Own.t", "")], &[]),
        check(Files::Project(project, own), trees, roots, cache)
        children_stated: false,
        cx.term(at.body)
        Disk(dir)
        else {
        Files::memory(&[]),
        Files::Memory((files.iter().map(|(n, t)| (n.to_string(), t.to_string()))).collect())
        for (n, marks) in decls {
        for (name, deps) in [("S", vec![]), ("S2", vec![s])] {
        for (rel, text) in files {
        for (scene, p, below) in [
        for cached in [false, true] {
        for cached in [false, true] {
        for cached in [false, true] {
        for name in APP {
        for name in names {
        for reader in readers {
        for round in 0..2 {
        for round in 0..2 {
        for row in rows.into_iter().chain(rows) {
        for way in WAYS {
        for way in WAYS {
        for way in WAYS {
        for way in WAYS {
        found.unwrap_or_else(|| panic!("the tree has no {name}"))
        fresh
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost(
        ghost("F.Advised", &["S.Far.{T}"], "T", "t"),
        ghost("F.AdvisedForAPath", &[], "L.M.D", "L.M.d"),
        ghost("F.AdvisedForAPathTaken", &["L.M"], "L.M.D", "L.M.d"),
        ghost("F.Alias", &["S.Root.Alias.{T, t}"], "T", "t"),
        ghost("F.AModuleInBraces", &["S.Root.{Near}"], "Type 1", "Type 0"),
        ghost("F.AtHandByAnImport", &["!S.Far.{T, t}"], "T", "t").with_lines(&[], &["S.Far"]),
        ghost("F.BehindPackage", &["package.L.M.{D, d}"], "D", "d"),
        ghost("F.BelowPrimUnnamed", &[], "Type 1", "Prim.Axiom.Lem"),
        ghost("F.BesideAnImport", &["S.Far.{T, t}"], "T", "t").with_lines(&[], &["S.Far"]),
        ghost("F.ByALine", &["Q.{T}"], "Type 1", "Type 0").with_lines(&names, &[]),
        ghost("F.ByALineWithNoTerm", &["Q.{T}"], "", "").with_lines(&names, &[]),
        ghost("F.Glob", &["S.Root.Near.*"], "N", "n"),
        ghost("F.GlobOfNoModule", &["S.Nowhere.*"], "Type 1", "Type 0"),
        ghost("F.Items", &["S.Root.Near.{N, n}"], "N", "n"),
        ghost("F.Member", &["S.Root.A.{t}", "S.Far.{T}"], "T", "t"),
        ghost("F.NoKit", &[], "Unit {0}", "omega"),
        ghost("F.NoLibrary", &["Near.{N, n}"], "N", "n"),
        ghost("F.Parent", &["kid.{N}"], "Type 1", "Type 0"),
        ghost("F.PastALine", &["S.Far.{T, t}"], "T", "t").with_lines(&covers, &[]),
        ghost("F.PrivateAlias", &["S.Root.Own.{O, o}"], "O", "o"),
        ghost("F.PrivateChild", &["S.Root.Hid.{H, h}"], "H", "h"),
        ghost("F.PrivateItem", &["S.Root.Mixed.{W, w}"], "W", "w"),
        ghost("F.Renamed", &["S.Root.Near.{N, n as m}"], "N", "m"),
        ghost("F.Syntax", &["S.Syn.{syntax ⟦◌⟧}"], "Type 1", "⟦Type 0⟧"),
        ghost("F.TheModule", &["S.Root.Near"], "Near.N", "Near.n"),
        ghost("F.TheModuleRenamed", &["S.Root.Near as Q"], "Q.N", "Q.n"),
        ghost("F.Unstated", &["!S.Far.{T, t}", "S.Far.{U}"], "T", "t"),
        ghost("F.UnstatedNotAtHand", &["!S.Far.{T, t}"], "T", "t"),
        ghost("S.Root.Mixed.In", &["S.Root.Mixed.{W, w}"], "W", "w"),
        ghost("S.Root.Near.Inside", &["S.Root.Hid.{H, h}"], "H", "h"),
        glob("F.GlobOfAnOwnChild.kid"),
        glob("S.Nowhere"),
        glob("S.Root.Near"),
        guest(
        guest(
        guest(
        guest(
        guest(
        guest(
        guest(
        guest(
        guest(
        guest(
        guest(
        guest("P.Fine", &["P.Hid"], &[("P.Hid", &[])], "Type 0", "P.Hid.ℕ"),
        guest("Q.G3", &["P.A"], &[("P.A", &["hid"])], "P.A.Col", "hid"),
        guest("Q.G4", &["P.A"], &[("P.A", &["mk"])], "P.A.Col", "mk.privf"),
        guest(name, &["package.Code"], lines, "Type 1", term)
        guest(name, &[module], &[(module, items)], ty, body)
        holds(&held, row, "with no cache");
        if let Made::Ghost(trees, ty, body) = &me.made {
        if let Made::Text(text) = &m.made {
        if let Some((dir, (threads, session_wanted))) = cache {
        if let Some(module) = at.text().trim().strip_prefix("lent ") {
        let (attacks, controls) = (self.attacks, self.controls);
        let (passes, unfolds, own, ownabs) = match open {
        let (roots, opts) = (strings(&["F.Face"]), CheckOptions::on(stack));
        let (roots, opts) = (strings(&["F.Private", "F.Module"]), CheckOptions::on(stack));
        let (trees, dir) = (vec![Tree::new("F", mods)], dir.0.clone());
        let (trees, module, text) = (trees.to_vec(), name.to_string(), text.to_string());
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let a = text("F.A", "abbrev pub K : Type 1\nK = Type 0\n");
        let all = [
        let app = project.library("app").expect("a library");
        let before = format!("before, {}", said(way));
        let below = vec![
        let below = |m: &Mod| Some(m.name.strip_prefix(name)?.strip_prefix('.')?.to_string());
        let built = match &m.made {
        let by_a_path = (name.rsplit('.').next())
        let c = check(Files::memory(&[]), trees, roots, None);
        let c = check_modules(&roots, &mut over(inner, trees), opts).expect("it opens");
        let c = check_modules(&roots, &mut over(inner, vec![tree]), opts).expect("it opens");
        let c = check_modules(&roots, &mut over(inner, vec![tree]), opts).expect("it opens");
        let cache = Some((self.0.0.join("cache"), way));
        let control = name
        let data = format!("pub data {n} : Type 0 where\n  y : {n}\n");
        let dir = std::env::temp_dir().join(name);
        let dir = TempDir::new(&format!("beside-{}-{}", way.0, way.1));
        let dir = TempDir::new(&format!("form-{}-{}", way.0, way.1));
        let dir = TempDir::new(&format!("{tag}-{}-{}", way.0, way.1));
        let dir = TempDir::new(tag);
        let disk = Disk::new(&format!("dependency-{}-{}", way.0, way.1), &files);
        let e = (listing.stopped.as_ref())
        let e = face.stopped.as_ref().expect("it stopped");
        let e = private.stopped.as_ref().expect("it stopped");
        let face = (c.modules.iter().find(|m| m.name == "F.Face")).expect("it is reported");
        let file = self.0.0.join("antt-project.json");
        let Finding::EndsAtAModule {
        let Finding::EndsAtNoModule { leaf, write } = &**finding else {
        let Finding::NoSuchName { leaf, .. } = &**finding else {
        let found = self.mods.iter_mut().find(|m| m.name == name);
        let fresh = goals(with_it, &TempDir::new("kept-goal-fresh"));
        let given = antt_terms::with_large_stack(move |stack| {
        let got = ["F.Module", "F.Item"].map(|reader| of(held, reader).1.is_empty());
        let held = check(Files::memory(&[]), vec![tree], roots, None);
        let held = check(Files::memory(&[]), vec![tree], strings(&["F.Face"]), None);
        let held = check(Files::memory(&[]), vec![world(row.0)], roots.clone(), None);
        let held = disk.check(library, roots.clone(), trees.clone(), WAYS[0]);
        let held = run("app", APP, true);
        let held = run(after);
        let identity = match &m.made {
        let imports = |first: &'static str| -> Vec<&str> {
        let inner: Box<Resolve<'_>> = Box::new(MemoryModules(Map::default()));
        let inner: Box<Resolve<'_>> = Box::new(MemoryModules(Map::default()));
        let inner: Box<Resolve<'_>> = match files {
        let lines: &[(&str, &[&str])] = &[("«package».Code", &[])];
        let listing = (c.modules.iter().find(|m| m.name == "F.Module")).expect("it is reported");
        let m = (self.mods.iter().find(|m| m.name == name)).ok_or_else(none)?;
        let made = |(name, tree, _): &(&str, &str, &str)| match with_a_term {
        let Made::Built(_, _, decls) = &me.made else {
        let Made::Built(_, uses, _) = built("", &[], uses, &[]).made else {
        let masked = masked.join("`");
        let masked: Vec<&str> = (wrong.split('`').enumerate())
        let me = self
        let mut from = 0usize;
        let mut mods = vec![
        let mut opts = CheckOptions::on(stack);
        let mut p = p().with(vec![
        let mut p = p().with(vec![
        let mut p = p();
        let mut project = Project::read(&file).expect("the project file");
        let mut refusals = REFUSALS.iter().chain(self.also);
        let mut tree = world("pub");
        let mut tree = world("pub");
        let mut tree = world("pub");
        let name = format!("antt-attack-priv-{tag}-{}", std::process::id());
        let none = || format!("the plug-in makes no `{name}`");
        let of_a_path = by_a_path
        let own = project.library(library).expect("a library");
        let own = |name: &&String| name.starts_with(&format!("{library}."));
        let private = &of(&held, &format!("F.D.Private{n}")).1;
        let private = (c.modules.iter().find(|m| m.name == "F.Private")).expect("it is reported");
        let project = self.project();
        let q = Tree::new("Q", Vec::new()).with(vec![
        let readers = Tree::new("F", Vec::new()).with(rows.iter().map(made).collect());
        let roots = readers.tried.clone();
        let roots = strings(&["F.Face", "F.Module"]);
        let roots: Vec<String> = leaves.iter().map(|(name, _)| name.to_string()).collect();
        let roots: Vec<String> = tried.iter().filter(own).cloned().collect();
        let run = |lib: &str| {
        let run = |library: &str, roots: [&str; 3], own_is_pub: bool| {
        let run = |trees: &[Tree]| {
        let s = project.libraries.len();
        let said = &of(&held, name).1;
        let said = &of(&held, name).1;
        let said = &of(&held, name).1;
        let shape = match self.imports_count {
        let Some(Matter::Scope(finding)) = e.message.matter() else {
        let Some(Matter::Scope(finding)) = e.message.matter() else {
        let Some(Matter::Scope(finding)) = e.message.matter() else {
        let stated = self.mods.iter().find(|m| m.name == name)?.children_stated;
        let stated = |imports: &[String]| -> Vec<crate::plugin::BuiltImport> {
        let table = table.as_ref().expect("the path ends at a row");
        let tree = Tree::new("F", vec![a, made, text("F.G.kid", "")]);
        let trees = vec![readers, specs(ROOT), library_l()];
        let trees = |far: &str| {
        let world = |with_it: bool| {
        let write = |rel: &str, text: &str| {
        let wrong = &of(&held, "F.Face").1;
        let wrong = &of(&held, name).1;
        let wrong = antt_terms::with_large_stack(move |stack| {
        library: &str,
        match (control, wrong.is_empty()) {
        Mod {
        Mod {
        Mod {
        mods.extend(with_it.then(|| text("F.P.Dec", "")));
        mods: vec![text("count_0", "pub x : Type 1\nx = Type 0\n")],
        mut m: Filling<'_, 't>,
        mut names: crate::names::NameTable<'_, 't>,
        name: &str,
        None => left().map_or(String::new(), |d| format!("not admitted: {:?}", d.status)),
        None,
        Ok(())
        Ok(at.text().into())
        Ok(PluginModule {
        on("F.Behind", "F.Lib", &["K"], "K", "F.Lib.K.routine"),
        on("F.Escaped", "F.Esc", &["a_b"], "a_b", "a_b.routine"),
        on("F.LikeAType", "F.Lib", &["Dec"], "Type 1", "Type 0"),
        on("F.Listed", "F.Lib", &["K", "Only.lone"], "K", "lone"),
        on("F.Module", "F.Lib", &["Only"], "Type 1", "Type 0"),
        on("F.NoModule", "F.Lib", &["K"], "K", "K.routine"),
        on("F.Pair", "F.Lib", &["K", "k"], "K", "k"),
        on("F.Prelude", "F.Lib", &["Unit", "one"], "Unit", "one"),
        on("F.Private", "F.Shy", &["K"], "Type 1", "Type 0"),
        on("F.Qualified", "F.Lib", &["K"], "K", "F.Lib.k"),
        on("F.Renamed", "F.Lib", &["K as L", "k"], "L", "k"),
        on("F.Through", "F.Deep", &["Lib.K", "Lib.k"], "K", "k"),
        on_a(
        on_a("P.G1", "P.A.Col", "P.A.hid"),
        on_a("Q.Fine", "P.A.Col", "P.A.shut"),
        on_a("Q.G1", "Type 0", "P.A.PrivT"),
        on_a("Q.G2", "Type 0", "P.A.H.ℕ"),
        on_a("Q.G5", "P.A.Col", "P.A.Rec.privf P.A.mk"),
        on_a("Q.G7", "P.A.IsRed", "unfold P.A.shut in refl"),
        on_a("Q.G8", "P.A.IsRed", "search P.A.privlem"),
        outcome.note(name, &wrong);
        outcome.note_held(&held, &roots);
        outside
        p.at("P.Hid").public = public;
        project
        project.libraries[app].deps.push(s);
        readers.push(guest(
        readers.push(guest(
        root: "count_0".into(),
        roots.clone(),
        roots.iter().map(String::as_str).collect::<Vec<_>>(),
        roots: Vec<String>,
        says.contains("`a_b` also names a module here, which is not meant either"),
        says.contains("`a_b` means something else here, so choose a name that is free here, say `X`: add `use F.a_b as X`"),
        says.starts_with("`Prim.x.y`: no module, record or data type `Prim.x` is in scope"),
        says.starts_with("`Top.T`: `Top` is being declared here, so `Top.` names nothing here. `Top` also names a module here, which is not meant either"),
        self
        self.mods.extend(tried);
        self.tried.extend(tried.iter().map(|m| m.name.clone()));
        Some(e) => e.words().into_owned(),
        stated.then(|| {
        TempDir(dir)
        text(
        text(
        text(
        text(
        text(
        text(
        text(
        text(
        text(
        text("F.Brings", "from F.E use a_b\n"),
        text("F.Brings", "from F.E use a_b\n"),
        text("F.Brings.a_b", ""),
        text("F.Brings.a_b", ""),
        text("F.Parent.a_b", ""),
        text("F.Parent.a_b", ""),
        text("F.Parent.kid", "pub data N : Type 0 where\n  n : N\n"),
        text("F.SyntaxPastAnOwnChild.S", ""),
        text("P.A", A),
        text("P.A.FineOwn", "from P.A use hid\nuse P.A.In\n"),
        text("P.A.FineShut", "pub from P.A use shut\n"),
        text("P.A.FineVia", "pub from P.A use H.secret as viaH\n"),
        text("P.A.In", TT).private(),
        text("P.A.Y1", "pub from P.A use hid\n"),
        text("P.A.Y2", "pub from P.A use H\n"),
        text("P.A.Y3", "pub from P.A use PrivT\n"),
        text("P.A.Y4", "pub from P.A use PrivT.pc\n"),
        text("P.A.Y5", "pub from P.A use Rec.privf\n"),
        text("P.A.Y6", "pub use P.A.In\n"),
        text("P.A.Y7", "from P.A use hid\npub from P.A use hid\n"),
        text("P.A.Y8", "unfoldable pub from P.A use hidwide\n"),
        text("P.A.Y9", "unfoldable pub from P.A use shut\n"),
        text("P.B", TT),
        text("P.FineDeep", "pub use P.Hid.Deep\n"),
        text("P.Hid", HID).private(),
        text("P.Hid.Deep", TT),
        text("P.X1", "pub use P.Hid as H\n"),
        text("P.X2", "pub from P use Hid\n"),
        text("P.X3", "use P.Hid as H\npub use P.Hid as H\n"),
        text("P.X4", "pub from P use Hid.secret, Hid\n"),
        text("P.X5", "pub use P.A.In\n"),
        text("P.X6", "from P.A use hid\n"),
        text("P.X7", "from P.A use Col\nx : Col\nx = P.A.hid\n"),
        text("P.X8", "unfoldable pub from P.A use shut\n"),
        text("P.X9", "unfoldable pub from P.Hid use secret\n"),
        text("Q.P.Hid.Evil", "from P.Hid use secret\n"),
        text("Q.T1", "from P.Hid use secret\n"),
        text("Q.T2", "from P.A use hid\n"),
        text("S.Open.In", TT).private(),
        text("S.Own", TT).private(),
        text("S.Own.Deep", TT),
        text("S.X1", "pub use package.S.Own\n"),
        text("S.X2", "use S.Own as H\npub use package.S.Own as H\n"),
        text("S.X3", "use package.S.Own as H\npub use S.Own as H\n"),
        text("S.X4", "from package.S.Open use hid\n"),
        text("S.X5", "from package.S.Open.In use t\n"),
        text("S.X6", "use package.S.Open\nx : Type 1\nx = Open.hid\n"),
        text("S.Y1", "use S.Own as H\npub use H\n"),
        text("S.Y2", "pub use H\nuse S.Own as H\n"),
        text("S.Y3", "use S.Open as O\nfrom O use hid\n"),
        text("S.Y4", "from O.In use t\nuse S.Open as O\n"),
        text("S2.T", "from S.Own use t\n"),
        text("Y.Hid", "pub secret : Type 1\nsecret = Type 0\n").private(),
        text("Y.HidSyn", "").private(),
        Tree {
        Tree::new(
        Tree::new(
        Tree::new("F", Vec::new()).with(vec![
        Tree::new("F", Vec::new()).with(vec![ghost("F.ByLeaf", &["S.Root.Near.{N, n}"], "N", "n")])
        trees: Vec<Tree>,
        tried: Vec::new(),
        use crate::matter::Matter;
        use crate::matter::Matter;
        use crate::matter::scope::{Came, Finding, ToBring, ToBringTheModule};
        use crate::matter::scope::{Came, Finding, ToBring};
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![f, s, library_l()],
        vec![p().with(tried.collect())],
        vec![p, q]
        vec![p]
        vec![p]
        vec![text("F.Top", "pub data T : Type 0 where\n  tt : T\n")],
        vec![text("L.M", "pub data D : Type 0 where\n  d : D\n")],
        vec![Tree::new("R", below).with(vec![
        vec![Tree::new("R", below).with(vec![
        vec![Tree::new("R", below).with(vec![file("R.M.Kid", "pub use R.M.Own as O\n")])]
        vec![Tree::new("Y", below)],
        way: (usize, bool),
        with_rows
        world("mod Own"),
        world("pub mod Own"),
        world(&open),
        world(A),
        world(false),
        world(false),
        world(true),
        world(true),
        write(
        write(
        write(
        write("app/antt-project.json", r#"{"name": "app", "src": "."}"#);
        write("src/Lib.antt", "");
        wrong => (name, wrong),
        wrong => (name, wrong),
        wrong => (name, wrong),
        wrong => (name, wrong),
        wrong if !says.is_empty() && wrong.starts_with(says) => (name, says),
        wrong if !says.is_empty() && wrong.starts_with(says) => (name, says),
        wrong if !says.is_empty() && wrong.starts_with(says) => (name, says),
        wrong if wrong.starts_with(says) => (name, says),
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = &**finding
        } else {
        })
        })
        })
        })
        })
        }) += 1;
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
    "`_` cannot be unfolded from here, so `_` has nothing to pass on",
    "`_` cannot be unfolded here",
    "`_` does not unfold here, so its calls cannot be opened",
    "`_` is private to `_` and the modules below it, so `_` cannot pass it on",
    "`_`: module `_` has no `_` that can be named from here: it is private to",
    "`_`: module `_` is private to `_` and the modules below it: to be named from",
    "`_`: no module, record or data type `_` is in scope",
    "`_`: remove `_` from this line, or mark it `_` in module `_`",
    "`_`: the module `_` cannot be had",
    "module `_` has no `_` that can be named from here: it is private to",
    "module `_` is private to `_` and the modules below it, so `_` cannot pass it on",
    "module `_`: is private to `_` and the modules below it: to be named from",
    "no value of record `_` can be made here with `_`: its field(s) `_` are private to",
    "the field `_` of record `_` is private to",
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    ("D1", "from P.A use Col, mk\nx : Col\nx = mk.privf\n"),
    ("F5", "unfoldable from P.A use shut\n"),
    ("Fine1", "from P.FineDeep.Deep use t\n"),
    ("Fine3", "from P.A.FineVia use viaH\n"),
    ("Fine4", "from P.PassD use secret, shut\n"),
    ("Fine5", "from P.A use Col\nx : Col\nx = P.A.shut\n"),
    ("FineP1", "x : P.A.Col\nx = P.A.red\n"),
    ("FineP2", "use P.Pass\nx : Pass.ℕ\nx = P.Pass.secret\n"),
    ("N2", "from P.A.FineOwn use hid\n"),
    ("N3", "from P.A.FineOwn use In\n"),
    ("N4", "from P.A.FineOwn.In use t\n"),
    ("N5", "use P.A.FineOwn\nx : Type 1\nx = FineOwn.In.t\n"),
    ("N6", "from P.FineAlias use H\n"),
    ("N7", "from P.FineAlias.H use secret\n"),
    ("P1", "x : Type 0\nx = P.Hid.ℕ\n"),
    ("P10", "f : P.A.PT → P.A.Col\nf P.A.PrivT.pc = P.A.red\n"),
    ("P2", "x : Type 1\nx = P.A.In.t\n"),
    ("P3", "x : Type 1\nx = P.Hid.Deep.t\n"),
    ("P4", "x : Type 1\nx = package.P.Hid.Deep.t\n"),
    ("P5", "use P.A\nx : Type 1\nx = A.In.t\n"),
    ("P6", "x : P.A.Col\nx = P.A.hid\n"),
    ("P7", "x : Type 0\nx = P.A.H.ℕ\n"),
    ("P8", "x : Type 0\nx = P.A.PrivT\n"),
    ("P9", "x : P.A.IsRed\nunfolding P.A.shut\nx = refl\n"),
    ("Q1", "use P.A\nfrom P.A use Col\nx : Col\nx = A.hid\n"),
    ("Q2", "use P.A\nx : A.H.ℕ\nx = A.H.secret\n"),
    ("Q3", "use P.A\nx : Type 0\nx = A.PrivT\n"),
    ("Q4", "use P.PassD as D\nx : Type 1\nx = D.own\n"),
    ("R1", "from P.A use hid\n"),
    ("R10", "from P.A use hidwide\n"),
    ("R11", "from P.PassD use own\n"),
    ("R12", "from P.PassD use H\n"),
    ("R13", "from P.PassD use wide\n"),
    ("R2", "from P.A use H\n"),
    ("R3", "from P.A.H use secret\n"),
    ("R4", "from P.A use secret\n"),
    ("R5", "from P.A use PrivT\n"),
    ("R6", "from P.A use pc\n"),
    ("R7", "from P.A use PrivR\n"),
    ("R8", "from P.A use Rec.privf\n"),
    ("R9", "from P.A use «hid»\n"),
    ("T3", "use P.A\nruleset rs = (A.privlem)\n"),
    ("T4", "from P.A use hidrs\n"),
    ("U1", "from P.Hid use secret\n"),
    ("U2", "from P use Hid\n"),
    ("U3", "from P use Hid.secret\n"),
    ("U4", "from P.A.In use t\n"),
    ("U5", "from P.Hid.Deep use t\n"),
    ("U6", "from package.P.Hid use secret\n"),
    ("U7", "from P.«Hid» use secret\n"),
    ("W1", "from P.A use Col\nx : Col\nx = P.A.hid\n"),
    ("W2", "from P.A use Col\nx : Type 0\nx = P.A.H.ℕ\n"),
    (files.iter().map(|(n, _)| n.to_string()))
    (text, places)
    )
    )
    )
    )
    )
    )
    )
    )
    )
    ) -> Result<(), Refusal> {
    ) -> Vec<Held> {
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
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
    );
    );
    );
    );
    );
    );
    )]);
    )]);
    )];
    *tree.at("F.Face") = built("F.Face", &[], &[("pub as-module", "F.A.K", "")], &[]);
    .with(readers);
    .with(vec![
    .with(vec![
    .with(vec![
    .with(vec![guest(
    .with(vec![text(
    .with(vec![text("F.D.K", reader), text("F.Out", reader)]);
    // (a root that has a text of its own)
    // (of a refusal, how it begins)
    // (of a refusal, how it begins)
    // (of a refusal, how it begins)
    // (of a refusal, how it begins)
    // (one module by two lines is one row, `pub` if either line is, whichever stands first)
    // (the header of `S.Root` after the change, and the readers that are checked anew, each with words that its refusal then holds, or none if it is accepted)
    // (the module's text after the change, and words that the reader's refusal then holds; none: its file stays)
    // (what is edited; the readers, each with its leaf; `S.Root`'s text; `S.Far`'s text before and after)
    // a finding at such a leaf says what the name is to bring
    // a name that a child of the module has: the finding says whether the plug-in gives that child, or a `mod` line of the text declares it
    // Another plug-in's root: texts, stated imports, lines. `Q.P.Hid.Evil` ends like a module below `P.Hid`.
    // D: a private field is projected, or a value is made of a record that has one.
    // every module that was tried has its row
    // F: a definition that came shut is unfolded, or the right to unfold it is claimed.
    // no refusal blames antt
    // P: it goes to a private module or row by a path, with no line that names the module.
    // Q: a term or a pattern goes to a private row through the module's name.
    // R: a `use` line names a private row of a module that is open.
    // T: a tactic or a ruleset is given a private lemma, or a private ruleset is named.
    // the first two as data (`crate::matter::scope`)
    // the third of these as data: a line that is given as data is told of no line to write
    // To declare `S` gives no right to what is private in it.
    // two that stand in `S`'s own tree, below the module to which what they name is private
    // U: a `use` line names a private module, or goes through one.
    // W: it goes to one by a whole path, beside a line that names the module.
    // what has nothing of the line's form: a row that denotes a module, a module by its own path, an item
    /// # Panics
    /// [`Outcome::note`] for each of `names`, by what `held` says of it.
    /// `name : Type 1 = Type 0`, with its marks (`private`, `abstract`, `unfoldable`)
    /// `wrong` is what is wrong with the module `name`. Empty: it is accepted.
    /// A [`Made::Ghost`] module with the `use` lines `uses`, each as for [`built`], and the stated imports `imports`.
    /// a node that has children and no text
    /// beginnings that count beside [`REFUSALS`]
    /// filled, that is, handed over as data: the imports stated, the `use` lines, and the definitions that it declares, each
    /// filled: the `use` trees that an AUTHOR wrote, each read by antt's own door and stated leaf by leaf; and one definition `x`, whose type and body are terms that the author
    /// in a project on disk; the number is the library whose session checks them
    /// in front of the message.
    /// no term. A body `= M.x` is no term: the plug-in cites the item `x` of the import `M`
    /// of a [`Made::Ghost`] module: its `use` lines
    /// of a [`Made::Ghost`] module: its stated imports
    /// The modules `roots`, checked in a session of `library` over the project's one cache.
    /// the names of the attacks and controls among `mods`: what [`Tree::with`] added
    /// The root is a node with no text.
    /// Unless there was an attack and a control, every attack was refused for what it attacks, and every control accepted. `when` goes
    /// whether an import's refusal counts as the attack's own, as over a cache, where the importer's cached file must not survive
    /// whether its parent has it as a `pub` child, where the plug-in states the parent's children
    /// whether the plug-in states its children; if not, the `mod` lines of its text do
    /// wrote, read with those leaves. A tree behind a `!` comes with the terms and is not stated. With an empty type the module declares nothing and hands antt
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ])
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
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
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    all.iter().map(|s| s.to_string()).collect()
    also: &'static [&'static str],
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(off.is_empty(), "{off:#?}");
    assert!(off.is_empty(), "{off:#?}");
    assert_eq!(
    assert_eq!(found, ("", cached), "{name} {when}: {what}");
    assert_eq!(found, rows);
    assert_eq!(found, rows);
    assert_eq!(found, rows);
    assert_eq!(found, rows);
    assert_eq!(of(&held, "F.D.K").1, "");
    assert_eq!(outcome.attacks + outcome.controls, tried.len());
    assert_eq!(with, without);
    assert_ne!(told[0], told[1], "PREMISE");
    attack(
    attack(
    attack(
    attack(
    attack(vec![inside()], AFTER_INSIDE, &[]);
    attack(vec![p()], OUTSIDE, &[]);
    attack(vec![p, q], &[], &[]);
    attack(vec![p, q], &[], &[]);
    attack_alone(
    attack_alone(&[inside()], AFTER_INSIDE);
    attack_alone(&[p()], OUTSIDE);
    attacks: usize,
    attacks_accepted: Vec<String>,
    attacks_not_tried: Vec<String>,
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
    Built(Vec<String>, Vec<UseLine>, Vec<(&'static str, &'static str)>),
    Cache, CheckOptions, Child, DeclReport, MemoryModules, ModuleOrigin, ProjectModules, Resolve,
    cache: Option<(PathBuf, (usize, bool))>,
    children_stated: bool,
    const APP: [&str; 3] = ["app.Uses", "app.Deep", "app.Fine"];
    const DECIDES: &str = "pub t : Dec (Unit {0})\nt = Dec.yes tt\n";
    const FAR: &str = "pub data T : Type 0 where\n  t : T\n\npub data U : Type 0 where\n  u : U\n";
    const FIELD: [(&str, &str); 1] = [("F.AField", "package.S.Far.{R.f}")];
    const FILES: &[(&str, &str)] = &[
    const GLOB: &str = "` is refused: a glob can stand only in the header of an antt file. List the names that are wanted";
    const KK: &str = "pub data Kk : Type 0 where\n  y : Kk\n";
    const LATE: &str =
    const MODULES: [&str; 4] = ["P.Hid", "P.Hid.Deep", "P.A", "P.A.In"];
    const NAMES: [(&str, &str); 3] = [
    const NEAR: &str = "pub data N : Type 0 where\n  n : N\n";
    const Q: &str = "pub data Kk : Type 0 where\n  y : Kk\n\nabbrev pub w : Type 0\nw = Dec Kk\n\nabbrev pub w2 : Type 0\nw2 = w\n";
    const REC: &str = "pub record R : Type 2 where\n  pub f : Type 1\n  pub g : Type 1\n";
    const TAKES: &str = "module (A : Type 0)\n\nabbrev pub k : Type 0\nk = A\n";
    const TOP: [&str; 3] = ["top.T1", "top.T2", "top.Fine"];
    const U: &str = "\n\nabbrev pub u : Type 1\nu = t\n";
    controls: usize,
    controls_refused: Vec<String>,
    decls: &[(&'static str, &'static str)],
    files: Files,
    fn at(&mut self, name: &str) -> &mut Mod {
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
    fn check(
    fn children(&self, name: &str) -> Option<Vec<Child>> {
    fn describe(&self) -> String {
    fn drop(&mut self) {
    fn end(self, when: &str) {
    fn fill<'t>(
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
    fn memory(files: &[(&str, &str)]) -> Files {
    fn module(&self, name: &str) -> Result<PluginModule, String> {
    fn new(name: &str, made: Made) -> Mod {
    fn new(root: &str, below: Vec<Mod>) -> Tree {
    fn new(tag: &str) -> TempDir {
    fn new(tag: &str, files: &[(&str, &str)]) -> Disk {
    fn note(&mut self, name: &str, wrong: &str) {
    fn note_held<S: AsRef<str>>(&mut self, held: &[Held], names: &[S]) {
    fn private(self) -> Mod {
    fn project(&self) -> Project {
    fn root(&self) -> &str {
    fn with(mut self, tried: Vec<Mod>) -> Tree {
    fn with_lines(self, uses: &[(&str, &str, &str)], imports: &[&str]) -> Mod {
    for ((name, _, begins), said) in rows.iter().zip(&without) {
    for (host, expected) in [
    for (made, given) in [
    for (marks, path, says) in [
    for (module, says) in rows {
    for (n, more) in [&[][..], &["F.R", "F.D"][..]].into_iter().enumerate() {
    for (n, stem) in [("Kk", "Kk"), ("a_b", "a_b")] {
    for (name, _) in rows {
    for (name, _) in texts {
    for (name, begins) in [
    for (name, text) in files {
    for (path, whole, in_the_table_of) in [
    for (scene, (child, p, h, z)) in scenes.into_iter().enumerate() {
    for (tag, after, anew) in &changes {
    for (tag, after, wrong) in &changes {
    for (what, leaves, root, before, after) in &scenes {
    for library in ["app", "mid", "S", "S2"] {
    for lines in [
    for m in trees.iter().flat_map(|tree| &tree.mods) {
    for n in 0..2 {
    for name in &roots {
    for row in rows {
    for way in WAYS {
    for way in WAYS {
    for way in WAYS {
    for way in WAYS {
    format!("{} helper threads, session wanted: {}", way.0, way.1)
    found.unwrap_or_else(|| panic!("{name} is reported"))
    Ghost(Vec<String>, String, String),
    imports: &[&str],
    imports: Vec<String>,
    imports_count: bool,
    let (_, wrong, from_cache) = of(held, name);
    let (disk, trees) = (Disk::new("project", FILES), s_trees(false));
    let (with, without) = (told(true), told(false));
    let after = "pub use F.Code as K\npub from F.A use other\npub from F.A use K\n";
    let before = "pub use F.Code as K\npub from F.A use other\n";
    let below = ["R.FineMod.In", "R.A1.In", "R.A2.In", "R.FineRow.In"];
    let below = below.map(|name| text(name, TT).private()).to_vec();
    let below = Tree::new("a_b", vec![text("a_b.M", "pub x : Type 1\nx = Type 0\n")]);
    let below = vec![
    let below = vec![
    let below = vec![
    let below = vec![text(
    let changes = [
    let changes: [Change<'_>; 4] = [
    let covers = [("", "L.M", "S")];
    let digit = Tree {
    let f = Tree::new("F", Vec::new()).with(tried);
    let f = Tree::new("F", Vec::new()).with(tried);
    let files = (FILES.iter()).map(|(path, _)| path.trim_end_matches(".antt").replace('/', "."));
    let files = [
    let files = [
    let files = files.each_ref().map(|(path, text)| (*path, &text[..]));
    let first = (stopped.as_ref()).or_else(|| decls.iter().flat_map(|d| &d.errors).next());
    let found = (wrong.as_str(), *from_cache);
    let found = held.iter().find(|m| m.0 == name);
    let found = rows.map(|(name, says)| match &*of(&held, name).1 {
    let found = rows.map(|(name, says)| match &*of(&held, name).1 {
    let found = rows.map(|(name, says)| match &*of(&held, name).1 {
    let found = rows.map(|(name, says)| match of(&held, name).1.as_str() {
    let glob = |path: &str| format!("the glob of `{path}{GLOB}");
    let globs = [
    let goals = |with_it: bool, dir: &TempDir| {
    let held = check(
    let held = check(Files::memory(&[]), trees, roots, None);
    let held = check(Files::memory(&[]), vec![tree, below], roots, None);
    let held = check(Files::memory(&[]), vec![tree, digit], roots, None);
    let held = check(Files::memory(&[]), vec![tree.clone()], roots, None);
    let held = check(Files::memory(&[]), vec![tree], roots, None);
    let held = check(Files::memory(&[]), vec![tree], roots, None);
    let held = check(Files::memory(&[]), vec![tree], roots, None);
    let held = check(Files::memory(&[]), vec![tree], roots, None);
    let held = check(Files::memory(&[]), vec![tree], roots, None);
    let held = check(Files::memory(&[]), vec![tree], roots, None);
    let held = check(Files::memory(&[]), vec![tree], roots, None);
    let held = check(Files::memory(&[]), vec![tree], roots, None);
    let held = check(Files::memory(&files), vec![y], roots.clone(), None);
    let held = check(Files::memory(files), trees, roots.clone(), None);
    let holds = |held: &[Held], (marks, module, item): (&str, bool, bool), when: &str| {
    let hosted = |name: &str, term: &str| {
    let kept = TempDir::new("kept-goal");
    let kid = "pub data W1 : Type 0 where\n  y : W1\n";
    let left = || decls.iter().find(|d| d.status != Status::Admitted);
    let m = text("F.M", "pub record Prim : Type 1 where\n  pub x : Type 0\n");
    let made = Made::Ghost(lines.iter().map(tree).collect(), ty.into(), body.into());
    let mut held = crate::session::HeldTexts::new(inner);
    let mut off = Vec::new();
    let mut off: Vec<String> = Vec::new();
    let mut outcome = Outcome {
    let mut outcome = Outcome::default();
    let mut outcome = Outcome::default();
    let mut readers = Vec::new();
    let mut s = Tree::new("S", below).with(vec![
    let mut text = format!("x {ty} {body}");
    let mut tree = world("pub");
    let names = [("", "S.Far", "Q")];
    let no_item = ROOT.replace("pub from S.Far use T as A\n", "");
    let on = |name: &str, module: &str, items: &[&str], ty: &str, body: &str| {
    let on_a = |name: &str, ty: &str, body: &str| guest(name, &["P.A"], &[("P.A", &[])], ty, body);
    let open = A
    let outside = &of(&held, "F.Out").1;
    let p = p().with(vec![
    let p = p().with(vec![
    let paths = ["P.Hid.", "P..Hid", ".P.Hid", "P.{Hid}", "P.Hid ", ""];
    let places = (trees.iter())
    let plugins = (trees.into_iter().map(|t| Arc::new(t) as Arc<dyn Plugin>)).collect();
    let plugins = Plugins::new(plugins).expect("one for each root");
    let q = Tree::new("Q", vec![node("Q.P"), text("Q.P.Hid", "")]).with(vec![
    let q = Tree::new("Q", Vec::new()).with(vec![
    let r = "from F.M use Prim\n\nabbrev pub t : Type 1\nt = Prim.x.y\n";
    let read = (places.iter().filter(|(_, is)| *is || !stated))
    let reader = "from F.X.DD use p\n\nabbrev pub g : Type 1\ng = p\n";
    let readers = ["F.Plain", "F.Goes", "F.Data"];
    let readers = || {
    let readers = || {
    let root = format!("{ROOT}pub mod Mixed\npub mod Same\n");
    let roots = f.tried.clone();
    let roots = strings(&["ByAPath", "ByALine"]);
    let roots = strings(&["F.Face", "F.Module", "F.Item"]);
    let roots = strings(&["F.Plain", "F.Goes", "F.Data", "F.Fine"]);
    let roots = tree.tried.clone();
    let roots = tree.tried.clone();
    let roots = tree.tried.clone();
    let roots = tree.tried.clone();
    let roots = tree.tried.clone();
    let roots = tree.tried.clone();
    let roots = tree.tried.clone();
    let roots = tree.tried.clone();
    let roots = tree.tried.clone();
    let roots = tree.tried.clone();
    let roots = tree.tried.clone();
    let roots = tried(&before, files);
    let roots = tried(&trees, files);
    let roots: Vec<String> = f.tried.iter().chain(&s.tried).cloned().collect();
    let rows = [
    let rows = [
    let rows = [
    let rows = [
    let rows = [
    let rows = [
    let rows = [
    let s = specs(&root).with(vec![
    let s2 = Tree::new("S2", Vec::new()).with(vec![
    let says = &of(&held, "F.Hosted").1;
    let says = &of(&held, "F.R").1;
    let says = &of(&held, "F.U").1;
    let says = &of(&held, "F.U").1;
    let scenes: [(&str, &str, &str, &str); 8] = [
    let scenes: [Scene<'_>; 7] = [
    let stack = antt_terms::StackBudget::UNLIMITED;
    let texts = [
    let told = [false, true, false].map(|with_it| {
    let told = |with_a_term: bool| {
    let top = text("F.Top", "pub data T : Type 0 where\n  tt : T\n");
    let tree = tree.with(rows.iter().map(|(module, _)| module.clone()).collect());
    let tree = Tree::new(
    let tree = Tree::new(
    let tree = Tree::new(
    let tree = Tree::new(
    let tree = Tree::new(
    let tree = Tree::new(
    let tree = Tree::new(
    let tree = Tree::new(
    let tree = Tree::new("F", vec![]).with(texts.iter().map(|(n, t)| text(n, t)).collect());
    let tree = Tree::new("F", vec![m]).with(vec![text("F.R", r)]);
    let tree = Tree::new("F", vec![top]).with(vec![text("F.U", user)]);
    let tree = |(module, items): &(&str, &[&str])| match items {
    let trees = vec![f, specs(ROOT), library_l()];
    let tried = (paths.iter().enumerate())
    let tried = vec![
    let tried = vec![
    let tried: Vec<String> = (files.chain(trees.iter().flat_map(|t| t.tried.clone()))).collect();
    let user = "use F.Top\n\nf : Type 0\nf = Top\n  where\n    Top : Type 0\n    Top = Top.T\n";
    let uses = (uses.iter())
    let what = "what is wrong with it, and whether it came from the cache";
    let with_rows: Vec<&str> = rows.iter().map(|(name, _)| *name).collect();
    let world = |a: &str| {
    let world = |lib: &str| {
    let world = |marks: &str| {
    let world = |open: bool| {
    let world = |own: &str| {
    let world = |public: bool| {
    let y = Tree::new("Y", vec![node("Y.E"), text("Y.E.Kid", TT)]);
    made: Made,
    match first {
    Memory(Vec<(String, String)>),
    Mod {
    Mod::new(name, made).with_lines(&[], imports)
    Mod::new(name, Made::Built(strings(imports), uses, decls.to_vec()))
    Mod::new(name, Made::Ghost(strings(trees), ty.into(), body.into()))
    Mod::new(name, Made::Nothing)
    Mod::new(name, Made::Text(text.into()))
    mods: Vec<Mod>,
    name: &str,
    name: String,
    Nothing,
    Ok(read.collect::<Result<Vec<_>, _>>()?.concat())
    outcome.end("");
    outcome.end("");
    outcome.end("");
    outcome.note_held(&held, &roots);
    p().with(vec![
    places: &[(Span, bool)],
    Project(Project, usize),
    public: bool,
    root: String,
    roots: Vec<String>,
    s.at("S.Own").public = own_is_pub;
    stated: bool,
    Status, check_modules, check_with,
    super::without_the_record(dir);
    Text(String),
    text: &str,
    Tree::new(
    Tree::new(
    Tree::new("P", below)
    trees: Vec<Tree>,
    tried: Vec<String>,
    turns(
    turns(
    turns(
    turns(
    type Change<'a> = (&'a str, String, &'a [(&'a str, &'a str)]);
    type Scene<'a> = (&'a str, &'a [(&'a str, &'a str)], &'a str, &'a str, String);
    uses: &[(&str, &str, &str)],
    uses: Vec<UseLine>,
    vec![s, s2]
    WithPlugins::new(Box::new(held), plugins).expect("each root is a library")
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
  blue : Col
  pc : PrivT
  privf : Col
  pub openf : Col
  pub pf : Col
  red : Col
  suc : ℕ → ℕ
  zero : ℕ
";
";
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
#[derive(Default)]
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
) -> Mod {
) -> Result<Vec<GuestUse>, Refusal> {
) -> Vec<Held> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! a stated import. The plug-in itself is trusted.
//! Attacks on who may name what under a plug-in's root (docs/packaging.md §1). The attacker writes a
//! be accepted.
//! Each attack is a module that must be refused in the words of [`REFUSALS`]. Each control, whose last name begins with `Fine`, must
//! text (a file, or the text of a plug-in's module), or data that a host takes from an author: the path of a `use` line, the name of
/// # Panics
/// [`Outcome::also`]: for attacks by what is no name of a module, or no path at all, which are rightly told just that.
/// [`p`] with attacks among its own modules. The `X` stand beside `P.A` and `P.Hid`: they may name `P.Hid` but not pass it on, and
/// `cache`: the directory, and one of [`WAYS`].
/// `P.A`. The name is not held to the children that the plug-in states.
/// `P.Hid` ([`HID`]) is private to `P`. `P.A` ([`A`]) is open and has private rows (names of its table), and `P.A.In` is private to
/// `Prim` is a module's name in every file. Behind an item that a line brings under that spelling, a path of two more names is refused as any dotted name that leads nowhere is.
/// `S.Own` has turned private.
/// `Y.E` has a child, and its plug-in makes no text for it. A name behind it is told the plug-in's reason, by a path as by a `use` line (by a
/// A [`Made::Ghost`] module that states the imports `imports` and no leaf. With its terms come the trees for `lines`: of each module the items that are listed, or with none
/// A `use` line given as data can say whether it brings a module or an item. `F.Lib` passes on an item `K` and a module `K`. A line that says
/// A `use` line sees through a passed-on module's name what the file sees by the module's own path where a plug-in makes the modules too: the reader below the module is
/// A `use` line that is handed over as data is read as a text's is, so the attacks of [`inside`] are not tried again
/// A `where` function, and the name under which antt keeps a definition's body. The lexer refuses such a name in a text; it does not read a line that is data.
/// A child that a host gives comes under readers that are kept, beside another thing of its characters in the parent's table: an item, a row for a module, what a glob brought, what a
/// A dependency's checked file, made in its own library's session while `S.Own` was `pub`, is met in another library's session after
/// A file whose `use` leaf ends at a spelling is held to all that the table says of that spelling, found or not ([`crate::scope::Asked`]). `F.Lib` passes on a module `K`, and comes
/// A file's operator `a_b`, declared or bound by a clause, is another name than the atom `a_b`, and does not hide a path that begins with the atom. Here `a_b` is a plug-in's root with no text, so the
/// A filled module's checked file is held to what its stated leaves asked of other tables and looked at, though no term comes with them: after an edit of the module that a leaf leads
/// A function that is spelled like a module which a line brings hides that module in its own clauses too, and the refusal of a path behind it says that the module is not meant.
/// A hole's goal prints the prelude's `Dec`. A child `Dec` hides that name, so the goal is printed by another. A file keeps the goal, and it goes with the child.
/// A host gives the text `F.P` a child, and takes it away again. What the text means turns on that as it would on a `mod` line. So a check over the cache says what a check
/// A host's lines see a library from outside, wherever the module stands that they are read for, and whatever else the host states. Through a row they go
/// A leaf of a `use` tree that comes with a term is read as a file's is, and its first name is a library's. What the module may name goes by where the module
/// A leaf that a filled module states is read when the module is filled, term or no term: a module that hands antt no term, as a file in which no function
/// A leaf that names what it takes holds the filled module's cached file to those names alone: the file does not outlive a name that goes or turns private, and it outlives a name
/// A leaf's first name meets no line of the module that it is read for: what a line of `uses` brings is no name of a leaf's, and covers no library for it. A stated import puts its
/// A name in the braces of a tree that a host gives with a term is an item, as on a file's `use` line. `F.Lib` passes on an item and a
/// A plug-in that has the modules `mods`. A module's children are the modules one name below it.
/// A project on disk. Libraries of files: `app`, which declares `S`; `mid` and `top`, which declare `app` alone. Plug-ins' roots: `S`,
/// A refusal states a module's name as a text writes it, so that it can be copied back: `«package».Code`, which bare would be read as the root and then `Code`. One of these refusals is
/// a text whose `mod` lines are read
/// admitted, and one that stands beside it is refused.
/// An entry that a host opens stands below what its name is below, as a checked text does. Each row says what each import line
/// and try nothing.
/// are outsiders to `P.A`. The `Y` stand below `P.A`: they may name its private rows but not pass them on.
/// as data.
/// Before a check that is a control: with nothing changed, each module's cached file holds. The record of what was judged (`crate::judged`) is taken out of the cache directory `dir`,
/// begins like the first. So one of these counts only where the refusal goes on to give [`ITS_REASON`].
/// by what the row shows. A first cure took the module's table from whatever the text had at hand: so a line's meaning, and whether a private name could be had, hung on whether the
/// child of it (`A.In.t`): both roads lead into a plug-in's module.
/// Each library's modules are checked in a session of that library. The attacks among the plug-ins' modules: [`s_trees`].
/// Each module may name `P.Hid` but not pass it on. Its line's path is malformed, and must not be read as `P.Hid`.
/// Each of `uses` is `[unfoldable] [pub] use path [as rename]`: the marks, the path, the new name or nothing. Among the marks `as-item` or `as-module` says the line's
/// Empty: nothing.
/// escape, for a `pub` child and a private one.
/// filled module declares. The parent's cached file goes, so a check over the cache says what a check from nothing says, in every way of a cache, for a plain name and for one that needs an
/// form ([`UseLine::form`]).
/// from nothing says: of `F.P`, and of `F.Z`, which reads it.
/// gave: `-` refused, `pub` the `pub` rows, `all` every row.
/// has a clause, is told of a bad leaf what a module whose terms come with the leaf is told, in the same words.
/// has given to a module is taken, however the path writes it.
/// host also imported the row's module, and a host is warned of nothing.
/// How a host's leaves, a module that is filled and a child that is given hold a module's name against an item's, however either is written.
/// How a refusal begins that says who may name, pass on or unfold what, with `_` for what stands between backticks. An attack that is
/// How the refusal of a module begins that imports a refused one. The import's refusal follows.
/// In each of [`WAYS`]: the world `before`, where every tried module is accepted, is checked twice, the second time from the cache.
/// In the words of a refusal a name in marks meets the module of its characters also where it is hidden in its own signature: that it names a module too is told, as for a plain name.
/// In the words of a refusal a name that is written with an escape meets the module of its characters. Where a `use` line is advised: a name that a line
/// is private to it. A text can write one module in several ways: by its whole name, behind `package.`, and through a name that another line of the header brings.
/// it be told the same with every mark in the tree `pub` and `unfoldable`? If so, it tries nothing: cut it.
/// it. `P.Pass`, a text, and `P.PassD`, which is filled, pass on `pub` rows that they may name, which is lawful. What they pass on
/// itself stands.
/// makes another module of the one that states it: no cached file outlives that.
/// module at hand and does no more.
/// module declares, beside a module that a stated line brings and beside a child that is given; and what a text brings, beside a child that is given.
/// module under `K`, and under `Unit`, which the prelude has too; a module alone under `Only`, and under `Dec`, which is a type of the prelude's.
/// Modules outside the tree of [`inside`], which go through its controls. One that imported a refused module would be refused for that,
/// Modules outside the tree of [`p`]. The rows `P` write a whole path with no line that names the module, or go on from a module's name to a
/// of a term that a host hands in. The other is of a module that exports syntax, which only a plug-in's module can.
/// One thing under one name, where the item stands in marks: a filled module and a text under a plug-in's root are refused it as they are a plain one. What a filled
/// path it was told what a misspelled path is told).
/// path's head is nothing, and the tree has the child `M`.
/// private module cannot be brought.
/// refused in other words, for its syntax or for a misspelled name, has not been tried. Before you add a line, ask of its attack: would
/// since by it a root's file would not be looked at. The checks after the change go by the record that the control leaves, so they try the record too.
/// stays shut: only its own module and the modules below it can unfold it.
/// Terms that an author wrote, in a module that a plug-in fills. The plug-in states the imports and puts the import lines in force.
/// that comes to the module.
/// that does not.
/// The host gives the checked text its name, so the text stands below what that name is below, name by name: `P.AEvil` is not below
/// The leaves of the trees at `places` of `text`: all of them, or those that are `stated` alone.
/// The library `S` of the tests on the leaves that come with a term: `S.Root` is a text whose `mod` lines are read, `root` its header.
/// the module itself, `M` or `M as alias`.
/// The names of `files`, and of what was added to `trees` ([`Tree::with`]).
/// The plug-in states that `In` is a private child, so no line of the parent's text opens it.
/// The plug-ins `trees` over `inner`, with the texts of the modules that they do not build held in between.
/// The plug-ins of `S` and `S2`. `S.Own` is private to `S` unless `own_is_pub`. `S.Open` is open and has a private row, and `S.Open.In`
/// The text between a plug-in's brackets is read where it stands, not in the module that exports the syntax. And the syntax of a
/// The text of a [`Made::Ghost`] module, and where each of its trees stands in it, with whether the tree is stated.
/// The ways of a check over a cache: how many helper threads read it, and [`CheckOptions::session_wanted`].
/// Then the world `after`, where something has been closed, twice over that cache: attacks refused, controls accepted.
/// to pass on an item `K` too: each reader's cached file goes, whatever the form of its leaf, and a file that asks for another spelling keeps its own.
/// to, a check over the cache says what a check from nothing says, in all four ways. (Without the one record a kept file outlives a name that goes, behind a row;
/// Try each of `files` alone, as the one text of a check ([`check_with`]), not as a module of a graph.
/// Try the modules `files`, which are in memory, and those that were added to `trees`, as modules of one graph. `also` is
/// Two beginnings more, which count for the rows `P1`, `P2` and so on alone: a path with no line that names the module. A misspelled path's refusal
/// Unless the module `name` is accepted, and came from the cache or did not, as `cached` says.
/// What a check says of one module: its name, what is wrong with it (empty: nothing), and whether it came from the cache.
/// What a module is made of.
/// What a refusal that begins as one of [`REFUSALS_OF_A_PATH`] goes on to say, if a private module stands on the path's way.
/// What has come of a test's attacks and controls.
/// What is given as data has the whole name alone.
/// What is wrong with a module: what stopped it, or else the first error of a declaration, all its words; or else that one is not admitted.
/// Where a stated leaf leads hangs on the headers of the modules on its way, so a filled module's cached file does not outlive a change there that bears on the leaf; and it outlives one
/// Where the modules are that no plug-in has.
/// which declares nothing, and `S2`, which declares `S`.
/// which it brings passes on that row alone, and one that does not say passes on both. A line whose path ends at nothing of its form is refused. A line that comes to say its form
/// without the other, a record's field that goes.)
];
];
];
];
abbrev pub IsRed : Type 0
const A: &str = "\
const AFTER_INSIDE: &[(&str, &str)] = &[
const HAS_ERRORS: &str = "module `_`: has errors (";
const HID: &str = "\
const ITS_REASON: &str = "is private to `_` and the modules below it";
const OUTSIDE: &[(&str, &str)] = &[
const REFUSALS: &[&str] = &[
const REFUSALS_OF_A_PATH: &[&str] = &[
const ROOT: &str = "pub mod Near\nmod Hid\npub use S.Far as Alias\nuse S.Other as Own\npub from S.Far use T as A\n";
const TT: &str = "pub t : Type 1\nt = Type 0\n";
const WAYS: [(usize, bool); 4] = [(0, true), (2, true), (0, false), (2, false)];
data PrivT : Type 0 where
enum Files {
enum Made {
fn a_cached_file_does_not_outlive_a_change_of_where_its_leaf_leads() {
fn a_cached_file_does_not_outlive_a_given_child_that_comes_or_goes() {
fn a_cached_file_does_not_outlive_a_module_that_turns_private() {
fn a_cached_file_does_not_outlive_an_item_that_comes_beside_a_module() {
fn a_cached_file_does_not_outlive_the_marks_of_a_filled_module() {
fn a_cached_file_does_not_outlive_the_marks_of_a_texts_rows() {
fn a_cached_file_does_not_outlive_the_pub_of_a_mod_line() {
fn a_cached_file_is_held_to_the_names_that_a_leaf_takes() {
fn a_dependencys_checked_file_does_not_outlive_a_module_that_turns_private() {
fn a_file_is_held_to_what_its_stated_leaves_asked() {
fn a_files_operator_does_not_hide_a_path_that_begins_with_the_atom_of_its_characters() {
fn a_given_child_that_comes_beside_a_thing_of_its_characters_is_seen_over_a_cache() {
fn a_goal_that_a_file_keeps_goes_with_a_child_that_hides_what_it_prints() {
fn a_host_is_held_to_names_by_their_characters() {
fn a_host_is_refused_an_item_in_marks_beside_a_module_of_its_characters() {
fn a_hosts_line_goes_by_what_a_row_shows_whatever_else_the_host_imports() {
fn a_leaf_meets_no_line_of_the_filled_module() {
fn a_leaf_that_comes_with_a_term_is_read_as_a_files_and_begins_at_a_library() {
fn a_line_given_as_data_brings_what_its_form_says() {
fn a_line_whose_path_is_no_path_is_refused() {
fn a_module_of_the_tree_passes_on_nothing_private() {
fn a_modules_name_is_stated_as_a_text_writes_it_where_a_plug_in_has_the_module() {
fn a_name_behind_a_module_that_its_plug_in_does_not_make_is_told_the_plug_ins_reason() {
fn a_name_in_marks_that_is_hidden_in_its_own_signature_is_told_of_a_module_of_its_characters() {
fn a_name_in_the_braces_of_a_tree_that_comes_with_a_term_is_an_item() {
fn a_name_that_is_being_declared_is_told_of_a_module_of_its_spelling() {
fn a_path_behind_an_item_spelled_like_prim_is_refused_as_any_dotted_name_is() {
fn a_plug_ins_text_below_a_module_brings_its_private_name_through_a_row() {
fn a_stated_import_and_another_root_reach_nothing_private() {
fn a_stated_leaf_is_read_though_no_term_comes_with_it() {
fn a_text_does_not_open_a_child_that_is_stated_as_private() {
fn accepted(held: &[Held], name: &str, cached: bool, when: &str) {
fn an_authors_term_in_a_filled_module_reaches_nothing_private() {
fn an_entry_stands_where_its_name_says() {
fn an_outsider_reaches_nothing_private() {
fn an_outsider_that_is_the_checked_text_reaches_nothing_private() {
fn attack(trees: Vec<Tree>, files: &[(&str, &str)], also: &'static [&'static str]) {
fn attack_alone(trees: &[Tree], files: &[(&str, &str)]) {
fn built(
fn check(
fn control(dir: &std::path::Path) {
fn file(name: &str, t: &str) -> Mod {
fn ghost(name: &str, trees: &[&str], ty: &str, body: &str) -> Mod {
fn ghost_leaves(
fn ghost_text(trees: &[String], ty: &str, body: &str) -> (String, Vec<(Span, bool)>) {
fn guest(name: &str, imports: &[&str], lines: &[(&str, &[&str])], ty: &str, body: &str) -> Mod {
fn inside() -> Tree {
fn library_l() -> Tree {
fn names_that_antt_makes_cannot_be_brought() {
fn node(name: &str) -> Mod {
fn of<'h>(held: &'h [Held], name: &str) -> &'h Held {
fn over<'r>(inner: Box<Resolve<'r>>, trees: Vec<Tree>) -> WithPlugins<'r> {
fn p() -> Tree {
fn plain_names_over_a_project_reach_nothing_private() {
fn s_trees(own_is_pub: bool) -> Vec<Tree> {
fn said(way: (usize, bool)) -> String {
fn specs(root: &str) -> Tree {
fn strings(all: &[&str]) -> Vec<String> {
fn text(name: &str, text: &str) -> Mod {
fn the_checked_text_gets_nothing_private_through_a_module_of_the_tree() {
fn the_line_advised_for_a_path_in_marks_counts_a_modules_name_of_its_characters_as_taken() {
fn the_text_in_a_plug_ins_brackets_is_read_where_it_stands() {
fn the_text_that_is_checked_stands_where_its_name_says() {
fn tried(trees: &[Tree], files: &[(&str, &str)]) -> Vec<String> {
fn turns(tag: &str, before: Vec<Tree>, after: Vec<Tree>, files: &[(&str, &str)]) {
fn wrong(stopped: &Option<ElabError>, decls: &[DeclReport]) -> String {
from P.Hid use secret
hid : Col
hid = red
hidwide = red
impl Disk {
impl Drop for TempDir {
impl Files {
impl Mod {
impl Outcome {
impl Plugin for Tree {
impl TempDir {
impl Tree {
IsRed = Id Col shut red
lem = refl
loose = suc zero
mk = record { openf = red; privf = blue }
mod behind_rows;
privlem : IsRed
privlem = refl
PT = PrivT
pub data Col : Type 0 where
pub data ℕ : Type 0 where
pub lem : IsRed
pub mk : Rec
pub PT : Type 0
pub record Rec : Type 0 where
pub ruleset openrs = lem
pub secret : ℕ
pub shut : Col
record PrivR : Type 0 where
ruleset hidrs = lem
secret = suc zero
shut = red
struct Disk(TempDir);
struct Mod {
struct Outcome {
struct TempDir(PathBuf);
struct Tree {
type Held = (String, String, bool);
unfoldable hidwide : Col
unfoldable pub loose : ℕ
unfoldable pub wide : Col
unfolding shut
unfolding shut
use crate::build::{Level, Lhs, Node};
use crate::elab::error::ElabError;
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::plugin::{
use crate::project::{Library, Project, Source};
use crate::session::entry::{Entry, GuestScope, GuestUse, ImportLine, LeafForm, UseLine};
use crate::session::{
use crate::span::Span;
use P.Hid as H
use std::path::PathBuf;
use std::sync::Arc;
wide = red
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
};
