

























                       pub data T : N → N → Type 0 where\n\n";
                       pub o : N\no = p\n\nabbrev h : N\nh = o\n\nabbrev w : N\nw = unfold o in h\n\n\
                    own("p2", "scratch.App.p2"),
                    Some(own("v2", "scratch.App.v2")),
                "`ax` is private and `x` is `abbrev pub`, {MEET}: mark `ax` `pub`, or take `abbrev` off `x` (`ax` stands in the body of `via`, which unfolds for them)"
                "`ax` is private and `x` is `abbrev pub`, {MEET}: mark `ax` `pub`, or take `abbrev` off `x`"
                "`ax` is private and `x` is `abbrev pub`, {MEET}: mark `ax` `pub`, or take `abbrev` off `x`"
                "`ax` is private and `x` is `unfoldable pub`, {MEET}: mark `ax` `pub`, or take `unfoldable` off `x`"
                "`ax` is private and `x` is `unfoldable pub`, {MEET}: mark `ax` `pub`, or take `unfoldable` off `x`"
                "`ax` is private and stands in the signature of `x`, which is `pub`, {MEET}: mark `ax` `pub`"
                "`ax` is private and stands in the signature of `x`, which is `pub`, {MEET}: mark `ax` `pub`"
                "`B` is private and stands in the signature of `A`, which is `pub`, {MEET}: mark `B` `pub`"
                "`m2` is private and `x` is `unfoldable pub`, {MEET}: mark `m2` `pub`, name it on `x`'s `unfolding` line, or take `unfoldable` off `x`"
                "`p` is private and `f` is `pub` in an `abbrev` `mutual` block, {MEET}: mark `p` `pub` or `abbrev`, or take `abbrev` off the block"
                "`p` is private and `f` is `pub` in an `unfoldable` `mutual` block, {MEET}: mark `p` `pub` or `abbrev`, name it on the block's `unfolding` line, or take `unfoldable` off the block"
                "`p` is private and `g` is `pub` in an `unfoldable` `mutual` block, {MEET}: mark `p` `pub` or `abbrev`, name it on the block's `unfolding` line, or take `unfoldable` off the block"
                "`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, or take `abbrev` off `x` (`p` stands in the body of `far`, which unfolds for them)"
                "`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, or take `abbrev` off `x` (`p` stands in the body of `via`, which unfolds for them)"
                "`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub`, or take `abbrev` off `x`"
                "`p` is private and `x` is `unfoldable pub`, {MEET}: mark `p` `pub` or `abbrev`, name it on `x`'s `unfolding` line, or take `unfoldable` off `x` (`p` stands in the body of `r`, which unfolds for them)"
                "`p` is private and `x` is `unfoldable pub`, {MEET}: mark `p` `pub` or `abbrev`, name it on `x`'s `unfolding` line, or take `unfoldable` off `x` (`p` stands in the body of `r`, which unfolds for them)"
                "`p` is private and `x` is `unfoldable pub`, {MEET}: mark `p` `pub`, name it on `x`'s `unfolding` line, or take `unfoldable` off `x`"
                "`p` is private and stands in the signature of `D`, which is `pub`, {MEET}: mark `p` `pub` or `abbrev`"
                "`p` is private and stands in the signature of `R`, which is `pub`, {MEET}: mark `p` `pub` or `abbrev`"
                "`p` is private and stands in the signature of `x`, which is `pub`, {MEET}: mark `p` `pub` or `abbrev` (`p` stands in the body of `via`, which unfolds for them)"
                "`p` is private and stands in the signature of `x`, which is `pub`, {MEET}: mark `p` `pub` or `abbrev`"
                "`p` is private and stands in the signature of `x`, which is `pub`, {MEET}: mark `p` `pub` or `abbrev`"
                "`p` is private and stands in the signature of `x`, which is `pub`, {MEET}: mark `p` `pub` or `abbrev`"
                "`p` is private and stands in the signature of `x`, which is `pub`, {MEET}: mark `p` `pub` or `abbrev`"
                "`R0` is private and `x` is `abbrev pub`, {MEET}: mark `R0` `pub`, or take `abbrev` off `x`"
                "`S` is private and `x` is `abbrev pub`, {MEET}: mark `S` `pub`, or take `abbrev` off `x` (`S` stands in the body of `s0`, which unfolds for them)"
                "`S` is private and `x` is `abbrev pub`, {MEET}: mark `S` `pub`, or take `abbrev` off `x`"
                "`S` is private and `x` is `abbrev pub`, {MEET}: mark `S` `pub`, or take `abbrev` off `x`"
                "`S` is private and `x` is `unfoldable pub`, {MEET}: mark `S` `pub`, or take `unfoldable` off `x`"
                "`S` is private and stands in the signature of `x`, which is `pub`, {MEET}: mark `S` `pub`"
                "an `unfold … in` opens `g` and `x` is `abbrev pub`, {STUCK}: define what you need in a `pub` definition of its own, with the `unfold … in` there, and use its name here; or name `g` on `x`'s `unfolding` line, and `x` unfolds only where that does; or take `abbrev` off `x`"
                "an `unfold … in` opens `m1` and `x` is `unfoldable pub`, {STUCK}: name it on `x`'s `unfolding` line"
                "an `unfold … in` opens `p` and `x` is `unfoldable pub`, {STUCK}: name it on `x`'s `unfolding` line (the one for `p` stands in the body of `via`, which unfolds for them)"
                "an `unfold … in` opens `p` and `x` is `unfoldable pub`, {STUCK}: name it on `x`'s `unfolding` line"
                "an `unfold … in` opens `p` and `x` is `unfoldable pub`, {STUCK}: name it on `x`'s `unfolding` line"
                "an `unfold … in` opens `q` and `x` is `abbrev pub`, {STUCK}: define what you need in a `pub` definition of its own, with the `unfold … in` there, and use its name here; or name `q` on `x`'s `unfolding` line, and `x` unfolds only where that does; or take `abbrev` off `x`"
                "unfold-in-a-body-that-other-modules-can-unfold-opens-more-than-its-line"
                (
                ("scratch.M".to_string(), M.to_string()),
                ("scratch.M.C".to_string(), text.clone()),
                (own("p", "scratch.App.p"), Some(own("v1", "scratch.App.v1"))),
                ),
                .to_string(),
                .to_string(),
                at,
                own("p", "scratch.App.p"),
                own("p", "scratch.App.p"),
                Some(own("via", "scratch.App.via")),
                Some(own("via", "scratch.App.via")),
             abbrev pub x : (n : N) → Row n → Row n\nx z _ = tt\nx (s n) v = (unfold g in v.0, x _ v.1)\n"
            "`p` and `ax` are private and `x` is `unfoldable pub`, so other modules would meet names that they cannot write: mark each `pub`, or take `unfoldable` off `x`".to_string(),
            "`p` and `p2` are private and `x` is `abbrev pub`, so other modules would meet names that they cannot write: mark each `pub` or `abbrev`, or take `abbrev` off `x` (`p` stands in the body of `v1`, `p2` in that of `v2`, and those unfold for them)".to_string(),
            "`p`, `◌⊕◌` and `p'` are private and `x` is `unfoldable pub`, so other modules would meet names that they cannot write: mark each `pub` or `abbrev`, name them on `x`'s `unfolding` line, or take `unfoldable` off `x`"
            "`r` and `p` are private and stand in the signature of `x`, which is `pub`, so other modules would meet names that they cannot write: mark each `pub` or `abbrev` (`p` stands in the body of `via`, which unfolds for them)",
            "`T` is private and `x` is `abbrev pub`, {MEET}: mark `T` `pub`, or take `abbrev` off `x`"
            "A",
            "abbrev far : N\nfar = s p\n\nabbrev via : N\nvia = far\n\nabbrev pub x : N\nx = via\n",
            "abbrev pub x : N\nunfolding q\nx = s p\n".to_string(),
            "abbrev pub x : N\nx = f c\n",
            "abbrev pub x : N\nx = go\n  where\n    go : N\n    go = s p\n".to_string(),
            "abbrev pub x : N\nx = s ax\n",
            "abbrev pub x : N\nx = s p\n",
            "abbrev pub x : N\nx = s p\n".to_string(),
            "abbrev pub x : N\nx = unfold ax in s ax\n",
            "abbrev pub x : N\nx = unfold q in s q\n",
            "abbrev pub x : N\nx = unfold q in s q\n".to_string(),
            "abbrev pub x : Type 0\nx = S\n",
            "abbrev s0 : S\ns0 = c\n\nabbrev pub x : N\nx = f s0\n",
            "abbrev via : N\nunfolding ax\nvia = z\n\nabbrev pub x : N\nx = s via\n",
            "abbrev via : N\nvia = s ax\n\nabbrev pub x : N\nx = via\n",
            "abbrev via : N\nvia = s p\n\nabbrev pub x : N\nx = via\n",
            "abbrev via : N\nvia = s p\n\npub x : Vc via\nx = vc _\n",
            "abbrev via : N\nvia = unfold p in p\n\nunfoldable pub x : N\nx = via\n",
            "abbrev via : N\nvia = unfold p in p\n\nunfoldable pub x : N\nx = via\n".to_string(),
            "an `unfold … in` opens `p` and `f` is `pub` in an `unfoldable` `mutual` block, so other modules would meet a stuck constant that they cannot write: name it on the block's `unfolding` line",
            "an `unfold … in` opens `r` and `p` and `x` is `abbrev pub`, so other modules would meet a stuck constant that they cannot write: define what you need in a `pub` definition of its own, with the `unfold … in` there, and use its name here; or name `r` and `p` on `x`'s `unfolding` line, and `x` unfolds only where those do; or take `abbrev` off `x` (the one for `r` stands in the body of `via`, the one for `p` in that of `via`, and those unfold for them)",
            "ax",
            "axiom pub px : N\n\nabbrev pub x : N\nx = s px\n",
            "axiom pub x : Vc ax\n",
            "axiom pub x : Vc p\n",
            "B",
            "c",
            "D",
            "f",
            "f",
            "mod _ (k : N) where\n  pp : N\n  pp = k\n\n  abbrev pub x : N\n  x = scratch.App.pp z\n".to_string(),
            "mod _ (v : Vc p) where\n  pub x : N\n  x = z\n",
            "p",
            "p",
            "p",
            "p2 : N\np2 = z\n\nabbrev v1 : N\nv1 = p\n\nabbrev v2 : N\nv2 = p2\n\npub two : N → N → N\ntwo m n = m\n\nabbrev pub x : N\nx = two v1 v2\n".to_string(),
            "pub data D : Type 0 where\n  d : Vc p → D\n",
            "pub data Vc : N → Type 0 where\n  vc : (n : N) → Vc n\n\nabbrev pub x : N\nx = z\n  where\n    go : Vc p → N\n    go w = z\n".to_string(),
            "pub g : N → N → N\ng _ n = n\n\nunfoldable pub x : N\nx = g p ax\n",
            "pub r : N\nr = s p\n\nunfoldable pub x : N\nunfolding r\nx = r\n",
            "pub record R : Type 0 where\n  pub f : Vc p\n",
            "pub x : S → N\nx _ = z\n",
            "pub x : Vc ax\nx = vc ax\n",
            "pub x : Vc p\nx = vc _\n",
            "q",
            "r : N\nr = s p\n\nunfoldable pub x : N\nunfolding r\nx = r\n",
            "r : N\nunfolding q\nr = q\n\nabbrev pub x : N\nx = s r\n".to_string(),
            "R",
            "R.g0",
            "record R0 : Type 0 where\n  g0 : N\n\nabbrev pub x : Type 0\nx = R0\n",
            "unfoldable abbrev pub x : N\nunfolding q\nx = s p\n".to_string(),
            "unfoldable mutual\n  pub f : N → N\n  f z = unfold p in p\n  f (s n) = g n\n\n  g : N → N\n  g z = z\n  g (s n) = f n\n".to_string(),
            "unfoldable pub g : N\ng = z\n\nabbrev pub Row : N → Type 0\nRow z = Unit {0}\nRow (s n) = N × Row n\n\n\
            "unfoldable pub x : N → N\nx z = z\nx (s n) = p\n".to_string(),
            "unfoldable pub x : N\nunfolding ax\nx = s ax\n",
            "unfoldable pub x : N\nunfolding m1\nx = m2 z\n",
            "unfoldable pub x : N\nunfolding r\nx = s p\n",
            "unfoldable pub x : N\nx = go\n  where\n    go : N\n    go = unfold p in p\n"
            "unfoldable pub x : N\nx = s ax\n",
            "unfoldable pub x : N\nx = s p\n",
            "unfoldable pub x : N\nx = s p\n".to_string(),
            "unfoldable pub x : N\nx = unfold p in s p\n".to_string(),
            "unfoldable pub x : Type 0\nx = S\n",
            "unfoldable pub x : Vc p\nunfolding p\nx = vc _\n",
            "v1",
            "via",
            "via",
            "x",
            "x",
            "x",
            "x",
            "x",
            "x",
            "x",
            "x",
            "x",
            "x",
            "x",
            "x",
            "x",
            "{marks}mutual\n{line}  {first}f : N → N\n  f z = {names}\n  f (s n) = g n\n\n  {second}g : N → N\n  g z = z\n  g (s n) = f n\n\npub after : N\nafter = z\n"
            "{rest}"
            "{rest}"
            "{rest}"
            "{rest}"
            "{rest}"
            "{rest}: {:?} {:#?}",
            "{TWO}unfoldable pub y : N\nunfolding {line}\ny = z\n"
            && errors.len() == 1
            && errors[0].contains(" is private and `x` is `abbrev pub`, "),
            (
            ("f", MarksThatShow::Unfoldable, true),
            ("x", MarksThatShow::Abbrev, false),
            ("x", MarksThatShow::Abbrev, false),
            ("x", MarksThatShow::Abbrev, false),
            ("x", MarksThatShow::Both, false),
            ("x", MarksThatShow::Unfoldable, false),
            (&*stands_at, code),
            (&*stands_at, code),
            (&*stands_at, code),
            (**finding).clone(),
            (*may_be_abbreviations, *may_go_on_the_line),
            (abbreviations, line),
            (at, "private-name-in-a-body-that-other-modules-can-unfold"),
            (at, "private-name-in-a-pub-signature"),
            (one.item.whole(), one.item.module(), *may_be_abbreviations),
            (Some(&*whole), Some("scratch.M"), false),
            )),
            )),
            )),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            )]
            )],
            )],
            ..
            ..
            ..
            .collect()
            .map(|it| (item(&it.item), it.through.as_ref().map(item)))
            [("scratch.M", M), ("scratch.M.C", C)].map(|(n, t)| (n.to_string(), t.to_string()));
            ],
            ];
            A_CONSTRUCTOR,
            A_FIELD,
            AN_AXIOM,
            block("abbrev ", "", "pub ", "", "p"),
            block("unfoldable ", "  unfolding p\n\n", "", "pub ", "p"),
            block("unfoldable ", "  unfolding p\n\n", "pub ", "", "p"),
            block("unfoldable ", "", "", "pub ", "p"),
            block("unfoldable ", "", "pub ", "", "p"),
            check_with(&text, "scratch.M.C", &mut resolve, CheckOptions::on(stack))
            d.errors
            d.errors.is_empty() && d.status == status,
            d.status,
            declared,
            e.span.text(&text).to_string(),
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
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
            format!("`m2` is private and `x` is `abbrev pub`, {MEET}: mark `m2` `pub`, or take `abbrev` off `x`"),
            format!("`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, name it on `x`'s `unfolding` line, or take `abbrev` off `x`"),
            format!("`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, or take `abbrev` off `x` (`p` stands in the body of `g`, which unfolds for them)"),
            format!("`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, or take `abbrev` off `x`"),
            format!("`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, or take `abbrev` off `x`"),
            format!("`p` is private and `x` is `abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, or take `abbrev` off `x`"),
            format!("`p` is private and `x` is `unfoldable abbrev pub`, {MEET}: mark `p` `pub` or `abbrev`, name it on `x`'s `unfolding` line, or take `unfoldable` and `abbrev` off `x`"),
            format!("`p` is private and `x` is `unfoldable pub`, {MEET}: mark `p` `pub` or `abbrev`, name it on `x`'s `unfolding` line, or take `unfoldable` off `x` (`p` stands in the body of `g`, which unfolds for them)"),
            format!("`p` is private and `x` is `unfoldable pub`, {MEET}: mark `p` `pub` or `abbrev`, name it on `x`'s `unfolding` line, or take `unfoldable` off `x`"),
            format!("`p` is private and `x` is `unfoldable pub`, {MEET}: mark `p` `pub` or `abbrev`, name it on `x`'s `unfolding` line, or take `unfoldable` off `x`"),
            format!("`pp` is private and `x` is `abbrev pub`, {MEET}: mark `pp` `pub` or `abbrev`, or take `abbrev` off `x`"),
            format!("`r` is private and `x` is `abbrev pub`, {MEET}: mark `r` `pub`, or take `abbrev` off `x`"),
            format!("abbrev {PAIR}abbrev pub x : N\nx = f (s z)\n"),
            format!("{BLOCK}abbrev pub x : N\nx = m2 z\n"),
            format!("{BLOCK}unfoldable pub x : N\nx = unfold m1 in m2 z\n"),
            format!("{PAIR}unfoldable pub x : N\nunfolding f\nx = f (s z)\n"),
            format!("{R}abbrev via : N\nvia = unfold r p in p\n\nabbrev pub x : N\nx = via\n"),
            format!("{VC}abbrev via : N\nvia = s p\n\npub x : Vc via\nx = vc _\n"),
            format!("{VC}pub x : Vc p\nx = vc _\n"),
            format!("{VC}{R}abbrev via : N\nvia = s p\n\npub x : Vc r → Vc via\nx _ = vc _\n"),
            IN_A_BLOCK,
            let files = [
            let mut resolve = MemoryModules(files.into_iter().collect());
            MarksThatShow::Abbrev,
            MarksThatShow::Unfoldable,
            matter.code(),
            may_be_abbreviations,
            may_be_abbreviations,
            may_be_abbreviations,
            may_go_on_the_line,
            None => assert!(admitted, "{text}: {errors:#?}"),
            None,
            None,
            opened: o,
            panic!("no matter of the scope checker's: {}", e.words())
            panic!("no matter: {}", x.errors[0].words())
            panic!("{finding:?}")
            panic!("{finding:?}")
            panic!("{finding:?}")
            panic!("{finding:?}")
            panic!("{private:?}")
            panic!("{rest}: {:?}", d.errors)
            private,
            private: p,
            private: p,
            shown: d,
            shown: d,
            SIBLING.to_string(),
            Some(format!(
            Some(format!(
            Some(format!(
            Some(words) => assert_eq!((admitted, errors), (false, vec![words]), "{text}"),
            Status::Admitted,
            Status::Admitted,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            TWO,
            vec![
            vec!["`b` is private and `x` is `abbrev pub`, so other modules would meet a name that they cannot write: mark `b` `pub`, or take `abbrev` off `x`".to_string()]
            vec![(
            vec![(
            vec![((None, None, "A"), None)],
            vec![(own("ax", "scratch.App.ax"), None)],
            vec![(own("g0", "scratch.App.R.g0"), None)],
            vec![(own("p", "scratch.App.p"), None)],
            vec![(own("p", "scratch.App.p"), None)],
            vec![(own("p", "scratch.App.p"), None)],
            vec![(own("q", "scratch.App.q"), None)],
            vec![(own("S", "scratch.App.S"), None)],
            vec![format!(
        !admitted
        "abbrev pub x : N\nx = s a\n",
        "abbrev pub x : N\nx = s a\n".to_string(),
        "abbrev pub x : N\nx = s q\n",
        "abbrev pub x : N\nx = s q\n".to_string(),
        "abbrev pub x : N\nx = unfold a in s a\n",
        "abbrev via : N\nvia = s a\n\nabbrev pub x : N\nx = via\n",
        "abbrev via : N\nvia = s p\n\nunfoldable pub x : N\nunfolding p\nx = via\n",
        "abbrev x : N\nx = s p\n".to_string(),
        "abbrev x : Type 0\nx = S\n",
        "data T : Type 0 where\n  t : T\n\nabbrev pub x : N\nx = f1 (T.NoConfusion {0})\n",
        "from scratch.M use N, Vc\nfrom scratch.M.C use x\n\nt : Vc x\nunfolding x\nt = ?\n";
        "mod _ (B : Type 0) where\n  data T : Type 0 where\n    t : T\n\n  abbrev pub x : N\n  x = f1 (scratch.App.T.NoConfusion {0} B)\n",
        "mutual\n  pub data A : Type 0 where\n    ca : B → A\n\n  data B : Type 0 where\n    cb : B\n    cb2 : A → B\n",
        "p' : N\np' = z\n\ninfixl 6 ◌⊕◌\n◌⊕◌ : N → N → N\nm ⊕ n = m\n\nunfoldable pub x : N\nx = (p ⊕ p') ⊕ p\n",
        "pub r : N\nr = s p\n\nabbrev pub x : N\nx = r\n",
        "pub record R : Type 0 where\n  g0 : N\n\nabbrev pub x : R → N\nx r = R.g0 r\n";
        "pub x : N\nx = go c\n  where\n    go : S → N\n    go _ = z\n",
        "pub x : N\nx = s p\n",
        "pub x : N\nx = s p\n".to_string(),
        "pub x : N\nx = unfold p in s p\n",
        "pub y : N\ny = unfold q in s q\n\nabbrev pub x : N\nx = s y\n",
        "r : N\nunfolding p\nr = p\n\nunfoldable pub x : N\nunfolding r\nx = s p\n".to_string(),
        "r : N\nunfolding p\nr = s p\n\nunfoldable pub x : N\nunfolding r\nx = r\n",
        "unfoldable pub x : N\nunfolding b\nx = s b\n",
        "unfoldable pub x : N\nunfolding m1 m2\nx = m2 z\n",
        "unfoldable pub x : N\nunfolding p\nx = s p\n",
        "unfoldable pub x : N\nunfolding p\nx = s p\n".to_string(),
        "unfoldable pub x : N\nunfolding p\nx = unfold p in s p\n",
        "unfoldable pub x : N\nunfolding q\nx = s b\n",
        "unfoldable pub x : N\nunfolding r p\nx = s p\n",
        "unfoldable x : N\nx = s p\n".to_string(),
        "x : S → N\nx _ = z\n",
        "{:?}",
        "{errors:#?}"
        "{text}unfoldable pub x : N\nunfolding k\nx = k of\n"
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("a", "abbrev pub u : N\nu = x\n", false),
        ("abbrev pub x : N\nx = unfold ax in z\n", Status::Admitted),
        ("abbrev x : N\nx = s ax\n", Status::Admitted),
        ("axiom pub x : Vc a\n", Status::Axiom),
        ("axiom x : Vc ax\n", Status::Axiom),
        ("mod _ (v : Vc p) where\n  x : N\n  x = z\n", "x"),
        ("p", "abbrev pub u : N\nu = x\n", true),
        ("p", "pub u : Id N x x\nu = refl\n", true),
        ("p", "pub u : N\nu = x\n", false),
        ("p", "u : Id N x x\nu = refl\n", false),
        ("pub record R : Type 0 where\n  f : Vc p\n", "R"),
        ("pub x : N\nx = s ax\n", Status::Admitted),
        ("pub x : Vc a\nx = vc _\n", "x"),
        ("pub x : Vc q\nx = vc _\n", "x"),
        ("q", "pub u : Id N x x\nu = refl\n", false),
        ("T g u", false),
        ("T h h", true),
        ("T h w", false),
        ("T u g", false),
        ("T u u", false),
        ("T u v", false),
        ("T v u", false),
        ("T w h", false),
        ("x : Vc p\nx = vc _\n", "x"),
        (block("", "", "pub ", "pub ", "p"), None),
        (block("abbrev ", "", "pub ", "", "a"), None),
        (block("unfoldable ", "", "", "", "p"), None),
        (d.name.whole(), d.name.spelled(), &d.marks, d.in_a_block)
        (item.whole(), item.module(), item.spelled())
        (items.iter())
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
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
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
        // (a `pub` abstract definition that is not unfolded there shows nothing)
        // (a `pub` definition too: the constant is shut wherever that is)
        // (a data type's constructor; a record's `pub` field; a parameter of the `mod _` block around)
        // (a name on the line is not unfolded in the signature)
        // (a private definition with a line of its own would not unfold everywhere as an `abbrev`; one in a block takes no mark)
        // (an `abbrev` that has a line already can take the name on it)
        // (an `abbrev`; a `pub` definition)
        // (as data: the item has the whole name that the module above gives it, and is offered no `abbrev`)
        // (behind a private `abbrev`, which a print unfolds)
        // (by its module's whole path, inside a `mod _` block)
        // (in a `pub` signature: a definition's, and an axiom's)
        // (in a `where` block, which is part of the body: in a function's body, and in its type)
        // (in a clause of several)
        // (in a clause that is read twice)
        // (in a function of the `where` block; in the body of a private `abbrev` that the body names)
        // (listed with a definition that has a body: only what helps both is offered)
        // (named on the `unfolding` line, or in an `unfold … in`, which does not help)
        // (no member is `pub`; the block is abstract)
        // (no other module can come to see the body: the definition is abstract, or private)
        // (Of a definition of another file only its own name counts. What its line or its block unfolds with it is not known here, so these two are refused though the
        // (the block's line names it; it is an `abbrev`)
        // (the line names it; it is an `abbrev`, which unfolds anyway; nobody else sees the body)
        // (the line opens what its line names; the line names it)
        // (The member that names it is private. The block unfolds as a whole, so whoever unfolds the `pub` member sees that body too.)
        // (the private `abbrev` names what is allowed; the line opens what it names; its own line does)
        // (the private definition itself stands)
        // (through a definition on the line: a private one, and a `pub` one that is abstract)
        // (through a private `abbrev`)
        // (through a private `abbrev`; through two)
        // (to name one function of a `mutual` block is to unfold them all)
        // (two names in two bodies)
        // (unfolded there: on the line; on the line of what is on the line)
        // kernel would unfold the name there. The refusal offers the line, and that way out works.)
        [
        ]
        antt_terms::with_large_stack(move |stack| {
        assert!(
        assert!(!admitted, "{rest}");
        assert!(admitted, "{rest}: {errors:#?}");
        assert!(admitted, "{rest}: {errors:#?}");
        assert!(admitted, "{rest}: {errors:#?}");
        assert!(admitted, "{rest}: {errors:#?}");
        assert!(admitted, "{rest}: {errors:#?}");
        assert!(admitted, "{rest}: {errors:#?}");
        assert!(admitted, "{rest}: {errors:#?}");
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert!(c.stopped.is_none(), "{rest}: {:?}", c.stopped);
        assert!(c.stopped.is_none(), "{text}: {:?}", c.stopped);
        assert!(said(&c, "after").0, "{text}");
        assert!(said(&c, "p").0, "{rest}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!((admitted, told), (!shows, shows), "{user}{words:?}");
        assert_eq!((matter.kind(), e.reclassed()), (e.kind.clone(), false));
        assert_eq!(*may_be_abbreviations, abbreviations, "{rest}");
        assert_eq!(e.message.since(), Since::Whole, "{rest}");
        assert_eq!(errors, [words], "{rest}");
        assert_eq!(item(declared), (None, None, name), "{rest}");
        assert_eq!(listed(o), opened, "{rest}");
        assert_eq!(listed(p), private, "{rest}");
        assert_eq!(listed(p), private, "{rest}");
        assert_eq!(said(&c, "x"), (false, vec![words]), "{rest}");
        assert_eq!(said(&c, "x"), (false, vec![words]), "{rest}");
        assert_eq!(said(&c, "x"), (false, vec![words]), "{rest}");
        assert_eq!(said(&c, "x"), (false, vec![words]), "{rest}");
        assert_eq!(said(&c, "x"), (false, vec![words]), "{rest}");
        assert_eq!(said(&c, "x"), (false, vec![words]), "{rest}");
        assert_eq!(said(&c, "x"), (false, vec![words]), "{rest}");
        assert_eq!(said(&c, "x"), (false, vec![words]), "{rest}");
        assert_eq!(said(&c, "x").0, admitted, "{ty}");
        assert_eq!(said(&c, "y").0, admitted, "{line}");
        assert_eq!(said(&c, name), (false, vec![words.to_string()]), "{rest}");
        assert_eq!(said(&c, name), (false, vec![words]), "{rest}");
        assert_eq!(shown(d), (None, "x", &marks, false), "{rest}");
        assert_eq!(shown(d), (None, is.0, &is.1, is.2), "{rest}");
        assert_eq!(signature == crate::report::Signature::Admitted, admitted);
        c : N\nc = z\nb : N\nb = s c\nof : Out → N\nof _ = b\nk : (Out → N) → N\nk _ = z\n";
        check_with(&text, "scratch.App", &mut resolve, CheckOptions::on(stack))
        check_with(APP, "scratch.App", &mut resolve, CheckOptions::on(stack))
        d.errors.iter().map(|e| e.words().into_owned()).collect(),
        d.status == Status::Admitted,
        else {
        else {
        else {
        else {
        errors,
        format!(
        format!("{BLOCK}unfoldable pub x : N\nunfolding m1\nx = m2 z\n"),
        let (admitted, errors) = said(&c, "f");
        let (admitted, errors) = said(&c, "x");
        let (admitted, errors) = said(&c, "x");
        let (admitted, errors) = said(&c, "x");
        let (admitted, errors) = said(&c, "x");
        let (admitted, errors) = said(&c, "x");
        let (admitted, errors) = said(&c, "x");
        let (admitted, errors) = said(&c, "x");
        let (admitted, errors) = said(&c, name);
        let (admitted, words) = said(&c, "u");
        let (stands_at, code, finding) = found(&rest, name);
        let (stands_at, code, finding) = found(rest, "x");
        let (stands_at, code, finding) = found(rest, name);
        let [e] = &d.errors[..] else {
        let [one] = &private[..] else {
        let c = check(rest);
        let c = check(rest);
        let c = checked(&format!(
        let c = checked(&format!("{above}open mk {value} use x\n\n{user}"));
        let c = checked(&format!("{AX}{VC}{rest}"));
        let c = checked(&format!("{AX}{VC}{rest}"));
        let c = checked(&format!("{B}{rest}"));
        let c = checked(&format!("{F1}{rest}"));
        let c = checked(&format!("{S}{F}{rest}"));
        let c = checked(&format!("{S}{rest}"));
        let c = checked(&format!("{S}{rest}"));
        let c = checked(&format!("{TWO}pub x : {ty} → N\nx _ = z\n"));
        let c = checked(&format!("{VC}{rest}"));
        let c = checked(&format!("{VC}{rest}"));
        let c = checked(&rest);
        let c = checked(&rest);
        let c = checked(&rest);
        let c = checked(&rest);
        let c = checked(&rest);
        let c = checked(&text);
        let c = checked(rest);
        let c = checked(rest);
        let c = checked(rest);
        let c = checked(rest);
        let crate::matter::scope::Finding::PrivateInAShownBody {
        let d = c.decls.iter().find(|d| d.name == "x").expect("declared");
        let d = c.decls.iter().find(|d| d.name == name).expect("declared");
        let files =
        let Finding::PrivateInAPublicSignature {
        let Finding::PrivateInAShownBody {
        let Finding::UnfoldInAShownBodyOpensMoreThanTheLine {
        let mut resolve = MemoryModules(Default::default());
        let mut resolve = MemoryModules(files.into_iter().collect());
        let signature = c.decls.last().expect("x").signature;
        let Some(crate::matter::Matter::Scope(finding)) = x.errors[0].message.matter() else {
        let Some(matter @ Matter::Scope(finding)) = e.message.matter() else {
        let text = format!("from scratch.M use N, z, s, p, a, q, r, m1, m2\n\n{rest}");
        let text = format!("{ABOVE}{rest}");
        let told = words.iter().any(|it| it.contains("`p` is private"));
        let whole = format!("scratch.M.{}", one.item.spelled());
        let words = format!(
        let x = c.decls.iter().find(|d| d.name == "x").expect("declared");
        match refusal {
        mutual\n  m1 : N → N\n  m1 z = z\n  m1 (s n) = m2 n\n\n  m2 : N → N\n  m2 z = z\n  m2 (s n) = m1 n\n";
        p : N\np = z\n\npub r : N\nr = s p\n";
        r : N\nunfolding p\nr = p\n\n\
        said(&body, "x")
        said(&body, "x").1[0].ends_with(next),
        said(&c, "A"),
        said(&c, "x"),
        }
        } = &**finding
        } = &finding
        } = &finding
        } = &finding
        })
        };
        };
        };
        };
        };
        };
        };
        };
    (
    )
    ));
    );
    );
    );
    );
    );
    );
    );
    // (a block that the body reaches by one member: the other member's body is gone through too)
    // (a constructor is told as its type; so is an operator that is one; the line is not offered for what has no body)
    // (a definition that antt derives for a private data type is told as the type: by its bare name, and inside the type's block by the module's whole path)
    // (a private constructor, which is told as its type; a private field of a `pub` record, whose whole name goes through the record)
    // (a shut `pub` definition is held where a line opens it for other modules)
    // (in a block of types, a private one in a `pub` sibling's constructor)
    // (the projection function of a private field)
    // an `unfold … in`: in the body itself; in that of a private `abbrev`
    // in a `pub` signature: a definition; through a private `abbrev`; a private type of the same `mutual` block, which is no item yet
    // in a shown body: one name; two, each in the body of another definition; a block; what can be no `abbrev` and go on no line
    // no line in a `pub` axiom's signature. And an axiom that is only named on a line or in an `unfold … in`, where it seals nothing: the `abbrev` still unfolds everywhere.
    // What is accepted. A `pub` axiom anywhere. A private one in a body that stays shut, in a private definition, and in a private axiom's signature. A private `abbrev` with
    /// (the name, which is being declared and so is held by its spelling; the marks; in a block)
    /// (whole, the module that declares it, spelled)
    /// each: (the item, the definition in whose body it stands)
    /// The finding of the one error on `name`, the text at its place, and its code.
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
    ] {
    ] {
    ] {
    ] {
    ] {
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(!admitted, "{errors:#?}");
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(goal.contains("‹private scratch.M.p›"), "{goal}");
    assert!(said[0].ends_with("these need it too: `In`"), "{said:?}");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    const A_CONSTRUCTOR: &str = "data S : Type 0 where\n  c : S\n\npub f : {A : Type 0} → A → N\nf _ = z\n\nabbrev pub x : N\nx = f c\n";
    const A_FIELD: &str =
    const AN_AXIOM: &str = "axiom ax : N\n\nunfoldable abbrev pub x : N\nunfolding q\nx = s ax\n";
    const APP: &str =
    const AX: &str = "axiom ax : N\n\n";
    const B: &str = "abbrev b : N\nunfolding q\nb = q\n\n";
    const C: &str = "from scratch.M use N, r\n\nunfoldable pub x : N\nunfolding r\nx = r\n";
    const F1: &str = "pub f1 : {A : Type 1} → A → N\nf1 _ = z\n\n";
    const F: &str = "pub f : {A : Type 0} → A → N\nf _ = z\n\n";
    const IN_A_BLOCK: &str = "unfoldable mutual\n  pub f : N → N\n  f z = p\n  f (s n) = g n\n\n  g : N → N\n  g z = z\n  g (s n) = f n\n";
    const M: &str = "pub mod C\n\npub data N : Type 0 where\n  z : N\n  s : N → N\n\np : N\np = z\n\nabbrev a : N\na = z\n\npub q : N\nq = z\n\n\
    const M: &str = "pub mod C\n\npub data N : Type 0 where\n  z : N\n  s : N → N\n\npub data Vc : N → Type 0 where\n  vc : (n : N) → Vc n\n\n\
    const MEET: &str = "so other modules would meet a name that they cannot write";
    const MEET: &str = "so other modules would meet a name that they cannot write";
    const MEET: &str = "so other modules would meet a name that they cannot write";
    const MEET: &str = "so other modules would meet a name that they cannot write";
    const MEET: &str = "so other modules would meet a name that they cannot write";
    const MEET: &str = "so other modules would meet a name that they cannot write";
    const MEET: &str = "so other modules would meet a name that they cannot write";
    const PAIR: &str = "mutual\n  f : N → N\n  f z = z\n  f (s n) = g n\n\n  g : N → N\n  g z = p\n  g (s n) = f n\n\n";
    const R: &str = "r : N\nr = z\n\n";
    const S: &str = "data S : Type 0 where\n  c : S\n\n";
    const SIBLING: &str = "mutual\n  data A : Type 0 where\n    a0 : A\n\n  pub data B : Type 0 where\n    b0 : A → B\n";
    const STUCK: &str = "so other modules would meet a stuck constant that they cannot write";
    const TWO: &str = "p2 : N\np2 = z\n\nabbrev v1 : N\nv1 = p\n\nabbrev v2 : N\nv2 = p2\n\npub two : N → N → N\ntwo m n = m\n\nabbrev pub x : N\nx = two v1 v2\n";
    const TWO: &str = "r : N\nr = z\n\nabbrev g : N\ng = p\n\nabbrev u : N\nu = unfold p in g\n\nabbrev v : N\nv = unfold r in g\n\n\
    const VC: &str = "pub data Vc : N → Type 0 where\n  vc : (n : N) → Vc n\n\n";
    const VC: &str = "pub data Vc : N → Type 0 where\n  vc : (n : N) → Vc n\n\n";
    const VC: &str = "pub data Vc : N → Type 0 where\n  vc : (n : N) → Vc n\n\n";
    const VC: &str = "pub data Vc : N → Type 0 where\n  vc : (n : N) → Vc n\n\n";
    fn found(rest: &str, name: &str) -> (String, &'static str, Finding) {
    fn item(item: &NamedItem) -> Named<'_> {
    fn listed(items: &[ShownItem]) -> Listed<'_> {
    fn shown(d: &ShownDefinition) -> (Option<&str>, &str, &MarksThatShow, bool) {
    for (line, admitted) in [("o", false), ("o p", true)] {
    for (rest, at, opened, marks) in [
    for (rest, name) in [
    for (rest, name, at, private, abbreviations) in [
    for (rest, name, at, private, is, abbreviations, line) in [
    for (rest, name, words) in [
    for (rest, name, words) in [
    for (rest, status) in [
    for (rest, words) in [
    for (rest, words) in [
    for (rest, words) in [
    for (rest, words) in [
    for (rest, words) in [
    for (rest, words) in [
    for (rest, words) in [
    for (rest, words) in [
    for (text, refusal) in [
    for (ty, admitted) in [
    for (value, user, shows) in [
    for rest in [
    for rest in [
    for rest in [
    for rest in [
    for rest in [
    for rest in [
    for rest in [
    let (admitted, errors) = said(&c, "x");
    let (admitted, errors) = said(&c, "x");
    let above = "pub record R : Type 0 where\n  pub x : N\n\nabbrev pub mk : N → R\nmk n = record { x = n }\n\n";
    let block = |marks: &str, line: &str, first: &str, second: &str, names: &str| {
    let body = checked(&format!(
    let c = antt_terms::with_large_stack(move |stack| {
    let c = checked(
    let c = checked(
    let c = checked("pub record R : Type 0 where\n  f : N\n\nabbrev pub x : R → N\nx r = R.f r\n");
    let c = checked(&format!("{B}abbrev pub x : N\nx = s b\n"));
    let check = |rest: &str| {
    let d = c.decls.iter().find(|d| d.name == name).expect("declared");
    let goal = format!("{:?}", t.goals);
    let next = "need it too: `Out`, `In`. If you unfold them, and then these in turn, you'll meet: `b`, `c`";
    let own = |name: &'static str, whole: &'static str| (Some(whole), Some("scratch.App"), name);
    let said = said(&signature, "y").1;
    let signature = checked(&format!("{text}pub y : Out → N\ny _ = z\n"));
    let t = c.decls.iter().find(|d| d.name == "t").expect("declared");
    let text = "record In : Type 0 where\n  pub it : N\nrecord Out : Type 0 where\n  pub it : In\n\
    let text = format!("{ABOVE}{rest}");
    type Listed<'a> = Vec<(Named<'a>, Option<Named<'a>>)>;
    type Named<'a> = (Option<&'a str>, Option<&'a str>, &'a str);
    use crate::matter::scope::{Finding, MarksThatShow, ShownDefinition, ShownItem};
    use crate::matter::{Matter, NamedItem};
    use crate::message::Since;
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
//! A private definition cannot show up in a definition whose body other modules can come to see (`scope/shown.rs`).
/// A module sees the private names of the modules above it. Its shown definitions are held to the rule for those too, by what the module's table says.
/// A private `axiom` has a type and no body, so it is refused as a private data type is. Naming it on the `unfolding` line does not help, since nothing
/// A private `mutual` block of two functions.
/// A private data type, record or constructor has no body, so no print can unfold it: it stands in no shown body and in no `pub` signature.
/// An `abbrev` with an `unfolding` line of its own counts as unfolded only where that line's names unfold.
/// An `unfold g in e` in a shown body needs `g` on the definition's own line: antt makes a constant of the form, which is shut wherever `g` is.
/// bodies are held to the rule too, and the refusal says in whose body the name stands.
/// In a `mutual` block the marks and the line stand on the block, and `pub` on each member. The words say so. What follows a refused block is checked.
/// in it". When that is cured this text is refused, and the test wants another road or goes.)
/// not the rule: a module below names its parent's abstract definition on a line, and the scope checker does not have that definition's body: it is "not
/// One refusal lists every private definition that the body names, each once, in the order of the text. It stands at the first.
/// Other modules see the signature of every `pub` declaration, and it is read with nothing unfolded. So it names nothing private but an `abbrev` with no line.
/// The refusal names what each way out would ask for next, and behind that.
/// The three findings as data (`crate::matter::scope`): every field of each. (The words, whole: the tests below.)
/// The value that an `open` line defines counts by what it names.
/// The verdict does not turn on the order in which an `abbrev` is met beneath different `unfold … in`s. What a line opens for other modules counts.
/// Three sentences with a plural, a list or a block in them that no other test spells: whole, as `scope/shown.rs` said them before they were made of data.
/// unfolds it, and the refusal offers neither the line nor `abbrev`. A `pub` axiom's own signature is held to the rule as a definition's is.
/// What a print unfolds for an outsider is shown with the body: a private `abbrev` that the body names, and a definition that is unfolded there, private or not. Their
/// What every text below begins with: a type, a private abstract definition `p`, a private `abbrev` `a`, and a `pub` abstract definition `q`.
/// What is allowed, and what the rule does not look at.
/// What is refused, and the refusal's words whole: what is wrong, and the ways out that are open there.
/// Where a private name does come before a module that cannot write it, the print marks it, and does not write it bare. (The road that this text takes is a fault, and
/// Whether the declaration `name` is admitted, and the words of the errors on it.
const ABOVE: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\np : N\np = z\n\nabbrev a : N\na = z\n\npub q : N\nq = z\n\n";
const BLOCK: &str = "mutual\n  m1 : N → N\n  m1 z = z\n  m1 (s n) = m2 n\n\n  m2 : N → N\n  m2 z = z\n  m2 (s n) = m1 n\n\n";
fn a_block_of_functions_is_held_to_it_member_by_member() {
fn a_private_axiom_is_never_allowed() {
fn a_private_definition_in_a_shown_body_is_refused() {
fn a_private_definition_of_a_module_above_counts() {
fn a_private_name_that_reaches_another_module_is_printed_with_its_mark() {
fn a_pub_signature_names_nothing_private_that_stays_shut() {
fn an_abbrev_with_a_line_unfolds_only_where_its_line_does() {
fn an_opened_value_shows_what_it_names() {
fn an_unfold_in_a_shown_body_needs_its_names_on_the_line() {
fn checked(rest: &str) -> Checked {
fn one_refusal_lists_them_all() {
fn said(c: &Checked, name: &str) -> (bool, Vec<String>) {
fn the_plurals_and_the_block_of_the_rarer_sentences() {
fn the_refusals_are_findings() {
fn what_a_line_opens_counts_and_the_order_of_names_does_not() {
fn what_a_shown_body_may_name() {
fn what_a_shown_body_unfolds_is_shown_with_it() {
fn what_has_no_body_is_never_allowed() {
fn what_the_ways_out_ask_for_next_is_told_at_once() {
use crate::session::{CheckOptions, Checked, MemoryModules, Status, check_with};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
