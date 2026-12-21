
































































































































                        let own = own.or_else(|| said.find(". (`T` is a set: it stands here for "));
                        let own = said.find(". (`S` is a set: it stands here for ");
                        let said = e.message.finding();
                        said[..own.unwrap_or(said.len())].to_string()
                    && said.ends_with("(`S` is a set: it stands here for `sq`.)"),
                    (d.status, kinds, said, d.steps.elaboration, d.steps.kernel),
                    .all(|d| d.status == Status::Admitted);
                    .collect();
                    .filter(|d| d.name != "t")
                    .map(|e| {
                    assert!(m.contains(says), "{line}: {m}");
                    assert_eq!(s, Status::Rejected, "{line}");
                    sets_stand,
                    })
                "" => assert_eq!(s, Status::Admitted, "{line}: {m}"),
                "`search` made no use of `s≤`",
                "M",
                "one-of-two",
                "one-of-two-written",
                "{:?}",
                "{all}"
                "{said}"
                &entry,
                &mut MemoryModules(map),
                (
                )
                .any(|m| m.ends_with("never applied `Idle`")),
                .flat_map(|d| &d.errors)
                .iter()
                .iter()
                .map(|e| e.message.to_string()))
                // (a refusal at the set's name says besides what the set stands for)
                // (all but `t`: the lemmas, and the sets, of which nothing is asked)
                _ => {
                all.contains("`ruleset` cannot appear in a `where` block"),
                CheckOptions::on(stack),
                let d = (c.decls.iter().find(|d| d.name == "t")).expect("a report for t");
                let kinds: Vec<EK> = d.errors.iter().map(|e| e.kind.clone()).collect();
                let one = |t: &str, from: String, to: String| t.replace(&from, &to);
                let said: Vec<String> = (d.errors.iter())
                let sets_stand = (c.decls.iter())
                let text = one(&text, format!("({name})"), format!("({list})"));
                let text = one(&text, format!("({name}, "), format!("({list}, "));
                let text = one(&text, format!(", {name}, "), format!(", {list}, "));
                notes(written)
                notes(written).iter().any(|m| m.starts_with(idle)),
                one(&text, format!(", {name})"), format!(", {list})"))
                said.starts_with("path constructor `sq` short of its fields or dimensions is a cube of 2 dimensions")
                }
               pub c : N\nc = z\n\npub ruleset odd = (c)\n";
               pub f : N → N\nf n = n\n\npub law : (n : N) → Path N (f n) (f (f n))\nunfolding f\nlaw n = λ _. n\n\n\
               pub ruleset on = (law)\npub ruleset back = (← law)\npub ruleset up = (es)\n\n\
            "(f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k",
            "(f : ℕ → ℕ) (k : ℕ) → f (suc (k + zero)) ≡ f (k + suc zero)",
            "(k : ℕ) → dbl (k + zero) ≡ dbl k",
            "(k : ℕ) → k + zero ≡ k",
            "(k : ℕ) → k + zero ≡ k",
            "(k : ℕ) → suc (k + zero) ≡ suc k",
            "(n : ℕ) → suc (suc zero) ≤ suc (suc n)",
            "(n : ℕ) → suc zero ≤ suc n",
            "`lib.Low.law` in the list, without",
            "`lib.Low.law`",
            "`S` is `pub` and its member `shut-lemma` is not: whoever names the set from outside could not write its list",
            "by-hidden",
            "cannot be declared as a name",
            "dbl (suc zero + zero) ≡ dbl (suc zero)",
            "deeper",
            "from Face.Mid use it, D\n\npub ruleset S = (it, D.d)\n",
            "from lib.Low use N, E, f, on, back, up, odd\n\nh : N → N\nh n = n\n\nruleset own = (h)\n\nt : (law es n : N) → {ty}\nt law es n = {call}\n"
            "hidden",
            "inside",
            "its member `shut-lemma` is not",
            "its member `unseen` is not: whoever names the set from outside could not write its list. Mark its data type `pub`",
            "laws",
            "Low",
            "nested",
            "Odd (suc (suc (suc zero)))",
            "outside",
            "Path N (f n) n",
            "Path N (f n) n",
            "pub it : Unit {0}\nit = tt\n\npub data D : Type 0 where\n  d : D\n",
            "pub ruleset S = (open-lemma, shut-lemma)",
            "pub ruleset S = (seen, unseen)",
            "pub ruleset S = (← shut-lemma)",
            "ruleset : Type 1\nruleset = Type 0\n",
            "rw back ?",
            "simp (on, lib.Low.law) ?",
            "t = search (S)",
            "t = simp (S) refl",
            "t f k = simp (S) refl",
            "t f k = simp (S) refl",
            "t f k = simp (S, +-zero, S) refl",
            "t f k = simp (T) refl",
            "t k = search (S)",
            "t k = search (S)",
            "t k = simp (S) refl",
            "t k = simp (S) refl",
            "t n = search (S)",
            "t n = search (T)",
            "Top",
            "{:?}",
            "{:?}",
            "{m}"
            "{m}"
            "{m}"
            "{PRE}{block}
            &[("S", "+-zero"), ("T", "S, +-suc")],
            &[("S", "+-zero")],
            &[("S", "+-zero, +-suc")],
            &[("S", "+-zero, dbl")],
            &[("S", "cancel, suc-inj")],
            &[("S", "dbl-at, pos-one")],
            &[("S", "Even.base, Odd.base, Odd.step")],
            &[("S", "grows")],
            &[("S", "s≤, +-zero"), ("T", "z≤, S")],
            &[("S", "z≤, s≤")],
            &[("S", "← +-suc")],
            &[("S", "← +-zero")],
            (
            ("beside", "beside-written", "`simp` made no use of `z≤`"),
            (c.decls
            (d.notes.iter()).any(|(_, m)| m.ends_with("never applied `Z`")),
            (EK::ResourceLimit, Some(crate::elab::error::Limit::Rows))
            (s, k),
            (s, k, m, d.steps.elaboration, d.steps.kernel)
            (s, k.clone()),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            (t.errors[0].kind.clone(), t.errors[0].limit),
            ),
            );
            );
            );
            );
            .collect();
            .collect();
            .collect::<String>()
            .expect("what the set stands for");
            .find(". (`H` is a set: ")
            .fold(body.to_string(), |text, (name, list)| {
            .into_iter()
            .iter()
            .map(|(n, s)| (n.to_string(), s.to_string()))
            .map(|(name, list)| format!("ruleset {name} = ({list})\n\n"))
            .rev()
            assert!(
            assert!(
            assert!(
            assert!(all.contains(says), "{says}: {all}");
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            assert!(notes(busy).is_empty(), "{:?}", notes(busy));
            assert!(notes(by_the_set).is_empty(), "{:?}", notes(by_the_set));
            assert_eq!(d.status, Status::Admitted, "{n}: {:?}", d.errors);
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
            assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
            d.notes
            d.notes.iter().map(|(_, m)| m.clone()).collect::<Vec<_>>()
            F,
            F,
            let (s, _, m) = verdict(c, "S");
            let (s, k, m) = verdict(&c, "t");
            let (s, k, m) = verdict(c, n);
            let (s, k, m) = verdict(c, n);
            let (s, k, m) = verdict(c, n);
            let (s, k, m) = verdict(c, n);
            let (s, k, m) = verdict(c, n);
            let all = format!("{:?} {:?}", c.stopped, c.decls);
            let all = format!("{:?} {:?}", c.stopped, c.decls);
            let c = check_with(
            let c = check_with(&app, "lib.App", &mut low, CheckOptions::on(stack));
            let d = (c.decls.iter().find(|d| d.name == "t")).expect("a report for t");
            let d = (c.decls.iter().find(|d| d.name == n)).expect("declared");
            let mut low = MemoryModules([("lib.Low".into(), low.into())].into_iter().collect());
            let said = verdict(c, name).2;
            m.contains("2 constructors in scope here share this name"),
            match says {
            notes("none")
            notes("none")
            with(&src, |c| {
            }
            })
            });
        "f : Type 1\nf = Type 0\n  where\n    ruleset W = f\n",
        "mod _ (A : Type 0) where\n  f : Type 1\n  f = Type 0\n    where\n      ruleset W = f\n",
        "{head}ruleset S = (cancel, P.inj, Q.inj)\n\n{ty}t h k = simp S refl\n"
        "{head}{ty}t h k = simp (cancel, P.inj, Q.inj) refl\n"
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}data T : Type 0 where
        &'static [(&'static str, &'static str)],
        &'static str,
        &'static str,
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("((h : N) → N) → E n", "λ u. rw own ?", "here for `h`"),
        ("E n", "rw up ?", "it stands here for `lib.Low.es`"),
        ("E n", "search up", "in the list: `lib.Low.es`"),
        ("Face", "pub use Mid\n"),
        ("Mid", "pub from Low use it, D\n"),
        ("Path N (f n) n", "cc on", "the entry `lib.Low.law` is no"),
        ("Path N (f n) n", "grw odd ?", "`lib.Low.c`"),
        ("Path N (f n) n", "simp on ?", "`lib.Low.law`"),
        ("pub ruleset S = (open-lemma, Open)", ""),
        ("pub ruleset S = (open-lemma, seen)", ""),
        ("pub ruleset S = Shut", "its member `Shut` is not"),
        ("ruleset in = (x)\n", "«in»"),
        ("ruleset S = (shut-lemma, Shut, Open)", ""),
        ("ruleset S = (unseen, seen)", ""),
        (&[("S", "+-suc")], F, "t f k = simp (+-zero, S) refl"),
        (&[("S", "+-suc, +-zero")], F, "t f k = rw (S) refl"),
        (&[("S", "+-suc, ← +-zero")], F, "t f k = simp (S) refl"),
        (&[("S", "+-zero, +-suc")], F, "t f k = rw (S) refl"),
        (&[("S", "+-zero, +-suc")], F, "t f k = simp (S) refl"),
        (&[("S", "+-zero, over")], F, "t f k = simp (S) refl"),
        (&[("S", "s≤")], "(n : ℕ) → zero ≤ n", "t n = search (S)"),
        (&[("S", "z≤")], "(n : ℕ) → zero ≤ n", "t n = grw (S) z≤"),
        (&[("S", "← z≤")], "(n : ℕ) → zero ≤ n", "t n = search (S)"),
        )
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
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
        // (`+-suc` came in with `A`, so `Idle` brings nothing)
        // (`+-zero` was applied, and `A` has it too)
        // (`simp` could not take `bare-side`: a call will be told so, as of a list)
        // (a constructor is `pub` as its data type is)
        // (a constructor that did nothing is named where it is written, and not where a set brought it)
        // (a name that `open` brings in is the block's own, and no declared definition)
        // (a name that is bound elsewhere hides nothing at the call)
        // (a set has done something if it holds a definition to open, or a lemma that has proved a side condition or filled an argument)
        // (after the block nothing supplies the law record, which the goal does not show)
        // (innermost last: a set that lists a set is written out first)
        // (left to right the same lemma leads away from the goal's other side)
        // (what filled the argument is the name as written: the set did nothing)
        // (what was not admitted is the data type: a constructor is no declaration)
        // (written out one by one, the two would not be the shared name: `rw` refuses a shared name but takes each constructor alone)
        // a member fills an argument by its type, as a written name does
        // a member of a record type beside a lemma with such a premise
        // a member that is a definition to open, where it does not unfold
        // accepted: alone, among other entries, twice, nested, marked
        // constructors: alone, beside a lemma and through a set; of two data types that share their names; too few for the goal; to `grw`,
        // every tactic's list
        // refused by `simp`: a line of types that varies; a side that is a bare variable; an equation that goes on for ever
        // which reads one by synthesis; marked
        ] {
        ] {
        antt_terms::with_large_stack(move |stack| {
        assert!(
        assert!(
        assert!(
        assert!(m.contains("`←` marks one equation"), "{m}");
        assert!(m.contains("`←` marks one equation"), "{m}");
        assert!(m.contains("and `ℕ` is none of these"), "{m}");
        assert!(m.contains("is a `ruleset`"), "{m}");
        assert!(m.contains("lists the bare names of declared lemmas"), "{m}");
        assert!(m.contains("lists the bare names of declared lemmas"), "{m}");
        assert!(m.contains("nothing supplies that argument"), "{m}");
        assert!(m.contains(said) && !m.contains("`law`"), "{call}: {m}");
        assert!(notes("shared").is_empty(), "{:?}", notes("shared"));
        assert!(notes("some").is_empty(), "{:?}", notes("some"));
        assert!(notes("twice").is_empty(), "{:?}", notes("twice"));
        assert!(sets_stand, "{declared}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!((s, k, m[..own].to_string()), by_the_list);
        assert_eq!(by_the_set, by_the_list, "{declared}{body}\n{written}");
        assert_eq!(d.depends_on_unadmitted, ["Bad"]);
        assert_eq!(s, Status::Admitted, "{k:?} {m}");
        assert_eq!(s, Status::Admitted, "{k:?} {m}");
        assert_eq!(s, Status::Admitted, "{m}");
        assert_eq!(s, Status::Rejected, "{m}");
        assert_eq!(s, Status::Rejected, "{m}");
        assert_eq!(s, Status::Rejected, "{m}");
        assert_eq!(s, Status::Rejected, "{m}");
        assert_eq!(s, Status::Rejected, "{m}");
        assert_eq!(s, Status::Rejected, "{m}");
        assert_eq!(s, Status::Rejected, "{m}");
        assert_eq!(s, Status::Rejected, "{m}");
        assert_eq!(verdict, crate::session::Verdict::MemoryLimit);
        assert_ne!(*body, written, "the case names no set");
        assert_ne!(d.status, Status::Admitted);
        assert_ne!(s, Status::Admitted, "{m}");
        assert_ne!(s, Status::Admitted, "{m}");
        d.status,
        first.map(|e| e.kind.clone()),
        first.map(|e| e.message.finding()).unwrap_or_default(),
        for (by_the_set, written, idle) in [
        for busy in ["opening", "proving", "filling"] {
        for n in [
        for n in ["first", "after", "alone"] {
        for n in ["h·s", "H", "inside"] {
        for n in ["Nat·simp", "One", "Both", "a", "b", "c"] {
        for n in ["S", "before", "after"] {
        for name in ["by_simp", "by_search"] {
        format!(
        let (by_the_list, _) = told(format!("{PRE}{lemmas}\nt : {ty}\n{written}\n"));
        let (by_the_set, sets_stand) = told(format!("{PRE}{lemmas}\n{declared}t : {ty}\n{body}\n"));
        let (s, _, m) = verdict(c, "Applied");
        let (s, _, m) = verdict(c, "BackSet");
        let (s, _, m) = verdict(c, "backuse");
        let (s, _, m) = verdict(c, "Each");
        let (s, _, m) = verdict(c, "forth");
        let (s, _, m) = verdict(c, "OnBad");
        let (s, _, m) = verdict(c, "Opened");
        let (s, _, m) = verdict(c, "Shared");
        let (s, _, m) = verdict(c, "Sort");
        let (s, _, m) = verdict(c, "term");
        let (s, _, m) = verdict(c, "unproved");
        let (s, k, m) = verdict(c, "after");
        let (s, k, m) = verdict(c, "Bad");
        let (s, k, m) = verdict(c, "outside-bare");
        let (s, k, m) = verdict(c, "turned");
        let app = format!(
        let d = (c.decls.iter().find(|d| d.name == "after")).expect("declared");
        let d = (c.decls.iter().find(|d| d.name == "OnBadCon")).expect("a report");
        let declared: String = (sets.iter())
        let m = antt_terms::with_large_stack(move |stack| {
        let map: crate::hash::Map<String, String> = [("Base", base), ("P", p), ("Q", q)]
        let notes = |n: &str| {
        let own = m
        let src = format!("{PRE}{lemmas}\n{line}\n");
        let t = c.decls.last().expect("t");
        let told = |src: String| {
        let verdict = crate::session::Verdict::of(&c.decls, c.stopped.as_ref());
        let written = sets
        with(&src, move |c| {
        with(src, move |c| {
        with(src, move |c| {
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
        };
        };
    (
    )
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
    // (the sets, each with its list; the declaration's type; its body, with each set's name where its list may stand)
    ] {
    ] {
    ] {
    ] {
    ];
    ];
    abbrev pub nested : (a b : G) → mul (mul u b) a ≡ mul a b
    abbrev pub unit·s : (a : G) → mul u a ≡ a
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
    assert!(c.module("Top").expect("reported").verdict().builds());
    assert_eq!(by_the_list.0, Status::Admitted, "{}", by_the_list.2);
    assert_eq!(by_the_set, by_the_list);
    const F: &str = "(f : ℕ → ℕ) (k : ℕ) → f (k + suc zero) ≡ f (suc k)";
    for (line, says) in [
    for (sets, ty, body) in cases {
    for (src, says) in [
    for (ty, call, said) in [
    for src in [
    let after = |list: &str| {
    let base = "\
    let block = "
    let by_the_list = told(format!(
    let by_the_list = with(&after("(h·s)"), |c| verdict(c, "after"));
    let by_the_set = told(format!(
    let c = super::axioms::run_over(&texts, &["Top"], |opts| opts);
    let cases: &[Case] = &[
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let first = d.errors.first();
    let head = "from Base use ℕ, zero, suc, alt, W, wrap, ◌+◌, ◌≡◌, refl, cancel\nuse P\nuse Q\n\n";
    let lemmas = "
    let lemmas = "
    let low = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub data E : N → Type 0 where\n  es : (n : N) → E n → E (s (s n))\n\n\
    let p = "from Base use ℕ, suc, pred, ◌≡◌, Injective\n\nabbrev pub inj : Injective suc\ninj a b e = λ i. pred (e i)\n";
    let q = "from Base use ℕ, alt, pred, ◌≡◌, Injective\n\nabbrev pub inj : Injective alt\ninj a b e = λ i. pred (e i)\n";
    let sets = (1..=17).map(|k| format!("ruleset S{k} = (S{0}, S{0})\n", k - 1));
    let sets = String::from_iter(sets);
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!("{PRE}\nruleset S0 = refl\n{sets}\nt : zero ≡ zero\nt = search only S17\n");
    let src = src.to_string();
    let texts = [
    let told = |entry: String| {
    let ty = "t : (h : W → W → ℕ) (k : ℕ) → h (wrap suc (k + zero)) (wrap alt (k + zero)) ≡ h (wrap suc k) (wrap alt k)\n";
    nested a b = simp deeper refl
    pub ruleset deeper = (laws, unit·s)
    type Case = (
    unit·s = unit
    use crate::session::{CheckOptions, MemoryModules, check_with};
    use crate::session::{CheckOptions, MemoryModules, check_with};
    with(&after("H"), move |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    }
    }
    }
    }
    }
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    };
    };
  abbrev h·s : n ≡ zero
  abbrev inside : (f : ℕ → ℕ) → f n ≡ f zero
  abbrev pub assoc·s : (a b c : G) → mul (mul a b) c ≡ mul a (mul b c)
  abbrev pub bare-side : (n : ℕ) → n ≡ n + zero
  abbrev pub by-hidden : (a b c : G) → mul (mul a b) c ≡ mul a (mul b c)
  abbrev pub comm·s : (a b : G) → mul a b ≡ mul b a
  abbrev pub inside : (a b c : G) → mul (mul c b) a ≡ mul a (mul b c)
  abbrev pub left-comm·s : (a b c : G) → mul a (mul b c) ≡ mul b (mul a c)
  alt : ℕ → ℕ
  assoc·s = assocˢ
  b : T
  bad : zero → Bad
  bare-side (suc n) = ap suc (bare-side n)
  bare-side zero = refl
  base : Even
  base : Even zero
  base : Odd
  base : Odd (suc zero)
  by-hidden a b c = simp hidden refl
  comm·s = commˢ
  h·s = h
  inside a b c = simp laws refl
  inside f = simp H refl
  left-comm·s a b c = rw (← assocˢ, commˢ a b, assocˢ) refl
  mod _ (u : G) (unit : (a : G) → mul u a ≡ a) where
  open 𝓒 use comm as commˢ, assoc as assocˢ
  out : ℕ
  pub assoc : (a b c : G) → mul (mul a b) c ≡ mul a (mul b c)
  pub comm : (a b : G) → mul a b ≡ mul b a
  pub ruleset laws = (assoc·s, comm·s, left-comm·s)
  pub ruleset Opened = (assocˢ, commˢ)
  ruleset Bad = (bare-side, +-suc)
  ruleset H = (h·s)
  ruleset hidden = (assoc·s, +-zero)
  seen : Seen
  sq : (i j : 𝕀) → T [ i = 0 ↦ b | i = 1 ↦ b | j = 0 ↦ b | j = 1 ↦ b ]
  step : {n : ℕ} → Even n → Even (suc (suc n))
  step : {n : ℕ} → Odd n → Odd (suc (suc n))
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  s≤ : (m n : ℕ) → Le m n → Le (suc m) (suc n)
  s≤ : {m n : ℕ} → m ≤ n → suc m ≤ suc n
  unit : A
  unit-r : (a : A) → op a unit ≡ a
  unseen : Unseen
  wrap : (ℕ → ℕ) → ℕ → W
  zero : ℕ
  zero : ℕ
  z≤ : (n : ℕ) → Le zero n
  z≤ : {n : ℕ} → zero ≤ n
"
"
"
"
"
"
"
"
"
";
";
";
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
+-suc (suc n) k = ap suc (+-suc n k)
+-suc zero k = refl
+-zero (alt n) = ap alt (+-zero n)
+-zero (suc n) = ap suc (+-zero n)
+-zero (suc n) = ap suc (+-zero n)
+-zero zero = refl
+-zero zero = refl
-- the set supplies no argument, but its equation proves the condition once that is entered
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `ruleset S = (…)`: a name for a list of lemmas, end to end in one file.
/// `←` marks a member where the set is declared: the equation is taken right to left.
/// A `pub` set has only `pub` members, sets and constructors among them too. A set that is not `pub` lists what it likes.
/// A `where` block holds no set, whether its declaration stands at the top level or inside `mod _`: the parser refuses
/// A law whose side is a parameter of its `mod _` block may stand in a set of the block, and serves the calls inside the
/// A member is `pub` too if it comes through a module that another passes on, which no line of the file names, or behind a data type that is passed on.
/// A member that cannot be read as an entry is named, and the refusal says what the set stands for.
/// A name that a set has brought in may stand in the list again, and is then a given as any written name is.
/// A refusal names a member as the call could write it: its own last word may be a variable there, or another module's item.
/// A SET IS A NAMED LIST. A call with a set's name in its list, and the same call with the set's list written in the name's
/// A set may stand in a `mod _` block and list the block's own definitions. Used inside the block, such a member
/// A set stands for its members, in its place in the list; a set may list a set; one entry needs no parentheses.
/// A set that stands for more entries than antt writes out is a limit: nothing is said against the text.
/// block. After the block that side is an argument of the law, a bare variable: a call there is refused, by the set as by
/// call by the set would be refused.)
/// definition that each names. (By their text, which for a member is its bare name, the second would be no given, and the
/// filled from the list. Nothing is asked of a lemma where a set that lists it is declared.
/// notes, which name no member: [`the_note_names_a_set_and_not_its_members`].)
/// place, have one verdict, take the same steps in the elaborator and in the kernel, and say the same, but that a refusal at
/// set's name is still in scope, and a member's block parameters are arguments like any others: found by the match, or
/// shares the block's parameters with the declaration at hand, as its bare name written there would. After the block the
/// the list.
/// The note on what was never applied goes by the entries as they are written: a set is named if none of its members
/// The same of a constant: a law record that a set lists (where it is only a definition to open) and the list names again.
/// the set's name adds what the set stands for. Nothing is asked of a lemma where a set is declared. (What differs on purpose is
/// The word is reserved: a text that declares it as a name is told so, and a reserved word as a set's name likewise.
/// the word there.
/// Two definitions of two modules that have one name are two entries, by a set as by the list: `simp` tells entries apart by the
/// was applied, and no member is named by itself. A name met twice in one direction counts to each set that has it.
/// What a set may not list, and where its name may not stand.
a f k = simp Nat·simp refl
abbrev +-suc : (n k : ℕ) → n + suc k ≡ suc (n + k)
abbrev +-zero : (n : ℕ) → n + zero ≡ n
abbrev a : (f : ℕ → ℕ) (k : ℕ) → f (k + suc zero) ≡ f (suc k)
abbrev after : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
abbrev after : (f : ℕ → ℕ) (m : ℕ) → m ≡ zero → f m ≡ f zero
abbrev after : (f g : ℕ → ℕ) (post : ((n : ℕ) → n + zero ≡ n) → (n : ℕ) → g n ≡ n) (k : ℕ) → f (g k) ≡ f k
abbrev alone : (f g : ℕ → ℕ) (post : ((n : ℕ) → n + zero ≡ n) → (n : ℕ) → g n ≡ n) (k : ℕ) → f (g k) ≡ f k
abbrev ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
abbrev b : (f : ℕ → ℕ) (k : ℕ) → f (k + suc zero) ≡ f (suc k)
abbrev backuse : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
abbrev before : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
abbrev beside : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
abbrev beside-written : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
abbrev c : (f g : ℕ → ℕ) (e : (n : ℕ) → g n ≡ n) (k : ℕ) → f (g k + zero) ≡ f k
abbrev cancel : (f : ℕ → ℕ) → Injective f → (a : ℕ) → f (a + zero) ≡ f a
abbrev first : (f g : ℕ → ℕ) (post : ((n : ℕ) → n + zero ≡ n) → (n : ℕ) → g n ≡ n) (k : ℕ) → f (g k) ≡ f k
abbrev forth : (f : ℕ → ℕ) (k : ℕ) → f (k + suc zero) ≡ f (suc k)
abbrev grows : (n : ℕ) → n + zero ≡ (n + zero) + zero
abbrev Injective : (ℕ → ℕ) → Type 0
abbrev none : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
abbrev op-unit-r : (A : Type 0) (op : A → A → A) (L : IsUR A op) (a : A) → op a L.unit ≡ a
abbrev over : (B : 𝕀 → Type 0) (x : B 0) → (i : 𝕀) → B i [ i = 0 ↦ x | i = 1 ↦ coe 0 1 (j. B j) x ]
abbrev plusL : IsUR ℕ ◌+◌
abbrev pred : ℕ → ℕ
abbrev pub +-zero : (n : ℕ) → n + zero ≡ n
abbrev pub ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
abbrev pub cancel : (f : ℕ → ℕ) → Injective f → (a : ℕ) → wrap f (a + zero) ≡ wrap f a
abbrev pub Injective : (ℕ → ℕ) → Type 0
abbrev pub open-lemma : (n : ℕ) → n + zero ≡ n
abbrev pub outside : (G : Type 0) (mul : G → G → G) (𝓒 : IsComm G mul) (a b c : G) → mul (mul c b) a ≡ mul a (mul b c)
abbrev pub outside-bare : (G : Type 0) (mul : G → G → G) (𝓒 : IsComm G mul) (a b c : G) → mul (mul c b) a ≡ mul a (mul b c)
abbrev pub pred : ℕ → ℕ
abbrev pub refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
abbrev pub ◌+◌ : ℕ → ℕ → ℕ
abbrev pub ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
abbrev shared : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
abbrev shut-lemma : (n k : ℕ) → n + suc k ≡ suc (n + k)
abbrev some : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
abbrev suc-+ : (n k : ℕ) → suc (n + k) ≡ n + suc k
abbrev suc-inj : Injective suc
abbrev sym {ℓ} : {A : Type ℓ} {a b : A} → a ≡ b → b ≡ a
abbrev term : ℕ
abbrev turned : (f : ℕ → ℕ) (k : ℕ) → f (k + suc zero) ≡ f (suc k)
abbrev twice : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
abbrev unproved : (f g : ℕ → ℕ) (post : ((n : ℕ) → n + zero ≡ suc n) → (n : ℕ) → g n ≡ n) (k : ℕ) → f (g k) ≡ f k
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
after f g post k = simp (Z, +-zero, post) refl
after f k = simp (S, plusL) refl
after f m e = simp {list} refl
alone f g post k = simp (Z, post) refl
alt m + n = alt (m + n)
ap f p = λ i. f (p i)
ap f p = λ i. f (p i)
b f k = simp Both refl
backuse f k = simp (← Good) refl
before f k = simp (plusL, S) refl
beside f k = simp Mixed refl
beside-written f k = simp (+-zero, z≤) refl
by_search : (g : T → ℕ) → Path ℕ (g b) zero → Path ℕ (g b) zero
by_search g h = search S
by_simp : (g : T → ℕ) → Path ℕ (g b) zero → Path ℕ (g b) zero
by_simp g h = simp S h
c f g e k = simp (One, e) refl
cancel f _ a = ap (wrap f) (+-zero a)
cancel f _ a = ap f (+-zero a)
const PRE: &str = "\
data Bad : Type 0 where
data Even : Type 0 where
data Even : ℕ → Type 0 where
data Le : ℕ → ℕ → Type 0 where
data Odd : Type 0 where
data Odd : ℕ → Type 0 where
data Unseen : Type 0 where
data ◌≤◌ : ℕ → ℕ → Type 0 where
dbl (suc n) = suc (suc (dbl n))
dbl : ℕ → ℕ
dbl zero = zero
dbl-at : {n : ℕ} → Pos n → dbl (n + zero) ≡ dbl n
dbl-at {n} _ = ap dbl (+-zero n)
filling : (k : ℕ) → same k ≡ k
filling k = simp (if-one, Fills)
first f g post k = simp (+-zero, Z, post) refl
fn a_blocks_own_hypothesis_may_stand_in_its_set() {
fn a_law_record_written_after_a_set_that_lists_it_is_still_a_given() {
fn a_member_is_named_as_the_call_could_write_it() {
fn a_member_may_be_marked_back() {
fn a_member_that_is_a_square_is_named() {
fn a_name_written_after_a_set_that_holds_it_is_still_a_given() {
fn a_pub_set_has_only_pub_members() {
fn a_pub_set_may_list_what_comes_through_a_module_that_is_passed_on() {
fn a_set_can_be_replaced_by_its_list() {
fn a_set_does_not_stand_in_a_where_block() {
fn a_set_may_stand_in_a_module_block() {
fn a_set_of_too_many_entries_is_a_limit() {
fn a_set_stands_for_its_members() {
fn the_note_names_a_set_and_not_its_members() {
fn the_word_is_reserved() {
fn two_members_of_one_name_are_two_entries() {
fn verdict(c: &Checked, n: &str) -> (Status, Option<EK>, String) {
fn what_is_refused() {
fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
forth f k = simp Forth refl
grows n = sym (+-zero (n + zero))
if-le : (n : ℕ) → Le zero n → same n ≡ n
if-le n h = refl
if-one : Le zero (suc zero) → (n : ℕ) → same n ≡ n
if-one h n = refl
infix 4 ◌≡◌
infix 4 ◌≡◌
infix 4 ◌≤◌
infixl 6 ◌+◌
infixl 6 ◌+◌
Injective f = (a b : ℕ) → f a ≡ f b → a ≡ b
Injective f = (a b : ℕ) → f a ≡ f b → a ≡ b
mod _ (G : Type 0) (mul : G → G → G) (𝓒 : IsComm G mul) where
mod _ (k : ℕ) where
mod _ (n : ℕ) (h : n ≡ zero) where
none f k = simp (+-zero, Idle) refl
one-of-two : (n : ℕ) → Le zero n
one-of-two n = search Intro
one-of-two-written : (n : ℕ) → Le zero n
one-of-two-written n = search (z≤, s≤)
op-unit-r A op L a = L.unit-r a
open-lemma = +-zero
opening : (f : ℕ → ℕ) (k : ℕ) → f (same (k + zero)) ≡ f k
opening f k = simp (+-zero, Opens)
outside G mul 𝓒 a b c = simp (laws, 𝓒) refl
outside-bare G mul 𝓒 a b c = simp laws refl
over B x = λ i. coe 0 i (j. B j) x
plusL = record {{ unit = zero ; unit-r = +-zero }}
pos-one : Pos (suc zero)
pos-one = record { out = zero }
pred (alt n) = n
pred (suc n) = n
pred (suc n) = n
pred zero = zero
pred zero = zero
proving : (k : ℕ) → same k ≡ k
proving k = simp (if-le, Proves)
pub data Seen : Type 0 where
pub data W : Type 0 where
pub data ℕ : Type 0 where
pub data ℕ : Type 0 where
pub record IsComm (G : Type 0) (mul : G → G → G) : Type 0 where
pub ruleset Open = open-lemma
record IsUR (A : Type 0) (op : A → A → A) : Type 0 where
record Pos (n : ℕ) : Type 0 where
refl {a = a} = λ _. a
refl {a = a} = λ _. a
ruleset A = (+-zero, +-suc)
ruleset Applied = (+-zero zero, +-suc)
ruleset BackSet = (← Good)
ruleset Both = (One, +-suc)
ruleset Each = (Even.base, Odd.base)
ruleset Fills = (zero-le-one, +-suc)
ruleset Forth = (suc-+, +-zero)
ruleset Good = (+-zero, +-suc)
ruleset Idle = +-suc
ruleset Intro = (z≤, s≤)
ruleset Mixed = (+-zero, z≤)
ruleset Nat·simp = (+-zero, +-suc)
ruleset OnBad = (Applied, +-suc)
ruleset OnBadCon = (bad)
ruleset One = +-zero
ruleset Opens = (same, +-suc)
ruleset Proves = (zero-le, +-suc)
ruleset S = (op-unit-r, plusL)
ruleset S = (sq)
ruleset Shared = (base, +-suc)
ruleset Shut = (open-lemma, shut-lemma)
ruleset Sort = (ℕ, +-suc)
ruleset Turned = (← suc-+, +-zero)
ruleset Z = +-zero
same : ℕ → ℕ
same n = n
shared f k = simp (+-zero, A) refl
shut-lemma = +-suc
some f k = simp A refl
suc m + n = suc (m + n)
suc m + n = suc (m + n)
suc-+ (suc n) k = ap suc (suc-+ n k)
suc-+ zero k = refl
suc-inj a b p = λ i. pred (p i)
sym {a = a} p = coe 0 1 (i. p i ≡ a) refl
term = Good
turned f k = simp Turned refl
twice f k = simp (A, Idle) refl
unfolding same
unfolding same
unfolding same
unproved f g post k = simp (Z, post) refl
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};
zero + n = n
zero + n = n
zero-le : (n : ℕ) → Le zero n
zero-le n = z≤ n
zero-le-one : Le zero (suc zero)
zero-le-one = z≤ (suc zero)
}
}
}
}
}
}
}
}
}
}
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
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
