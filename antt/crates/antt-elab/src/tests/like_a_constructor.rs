



























                    .as_slice()
                    .collect::<Vec<_>>()
                    .map(|it| it.to_string())
                    p : ℕ → ℕ\np k = at k (λ t. elim t [ suc z0 ↦ z0 | # ↦ z0 | suc (suc n) ↦ n ])\n";
                "`{name}` names no constructor here, so it is a variable and matches every value; for the constructor write `z0`"
                "abbrev pub p : Opt (El ({dear})) → ℕ\np r = elim r [ No ↦ z0 | Yes x ↦ z0 ]\n"
                "{head}abbrev pub p : {ty} → {ty}\np = elim [ {cases} ]\n"
                "{head}abbrev pub p : {ty} → {ty}\np = elim [ {cases} ]\n"
                .collect();
                .collect();
                .collect();
                .filter(|(_, said)| crate::report::is_a_warning(said))
                .filter(|(_, said)| crate::report::is_a_warning(said))
                .filter(|note| note.kind == crate::report::NoteKind::VariableLikeAConstructor)
                .inspect(|note| assert!(note.kind.is_a_warning(), "{note:?}"))
                .map(|(_, said)| said.clone())
                .map(|(_, said)| said.clone())
                .map(|note| note.at.text(entry).to_string())
                at.iter()
                e.span.text(&entry(Under::NotAsZero, text)).to_string(),
                e.words().to_string(),
                Status::Admitted,
            "(ℕ × ℕ) × ℕ",
            "a flat elim of a scrutinee",
            "a flat elim under a let",
            "a flat elim's field",
            "a hypothesis's name",
            "a let's tuple",
            "a plain λ, a plain let",
            "a short name in another case",
            "a short name",
            "a tail elim, nested",
            "a tuple in a clause",
            "a tuple in a clause's field",
            "a tuple in a flat elim's field",
            "a type that a computation gives",
            "a variable that is used",
            "a variable's clause after it",
            "a where function",
            "a λ's tuple behind one",
            "a λ's tuple",
            "abbrev pub p : (n : ℕ) → El n × ℕ → ℕ\np (suc (suc k)) r = z0\np n r = let (Square, m) = r in m\n",
            "abbrev pub p : (n : ℕ) → El n → ℕ\np (suc (suc k)) r = z0\np n Squar = z0\n",
            "abbrev pub p : (n : ℕ) → El n → ℕ\np (suc (suc k)) r = z0\np n Square = z0\n",
            "abbrev pub p : (ℕ → ℕ) → ℕ\np zero = z0\n",
            "abbrev pub p : El (suc (suc zero)) → ℕ\np r = elim r [ No ↦ z0 | Yes Nothing ↦ z0 ]\n",
            "abbrev pub p : El (suc zero) → El zero\np No = Circle\np (Yes Square) = Square\n",
            "abbrev pub p : El (suc zero) → El zero\np r = elim r [ No ↦ Circle | Yes Squar ↦ Squar ]\n",
            "abbrev pub p : El (suc zero) → ℕ\np r = elim r [ No ↦ z0 | Yes dot ↦ z0 ]\n",
            "abbrev pub p : El (suc zero) → ℕ\np r = elim r [ No ↦ z0 | Yes Nothing ↦ z0 ]\n",
            "abbrev pub p : El (suc zero) → ℕ\np r = elim r [ No ↦ z0 | Yes Squar ↦ z0 ]\n",
            "abbrev pub p : El (suc zero) → ℕ\np r = elim r [ No ↦ z0 | Yes Square ↦ z0 ]\n",
            "abbrev pub p : El zero × ℕ → ℕ\np r = let (Squar, n) = r in n\n",
            "abbrev pub p : El zero × ℕ → ℕ\np r = let (Square, n) = r in n\n",
            "abbrev pub p : Empty ℕ → ℕ\np nil = z0\n",
            "abbrev pub p : Empty ℕ → ℕ\np zero = z0\n",
            "abbrev pub p : Forest → ℕ\np none = z0\n",
            "abbrev pub p : Locked → ℕ\nunfolding Locked\np zero = z0\n",
            "abbrev pub p : MyNat → ℕ\np zero = z0\n",
            "abbrev pub p : MyNat2 × ℕ → ℕ\np = λ (zero, n). n\n",
            "abbrev pub p : MyNat2 → ℕ\np zero = z0\n",
            "abbrev pub p : Pair → ℕ\np zero = z0\n",
            "abbrev pub p : Pick z0 → ℕ\np zero = z0\n",
            "abbrev pub p : Same ℕ → ℕ\np zero = z0\n",
            "abbrev pub p : Sealed → ℕ\np zero = z0\n",
            "abbrev pub p : Tree → ℕ\np none = z0\n",
            "abbrev pub p : Vec ℕ z0 → ℕ\np Nil = z0\n",
            "abbrev pub p : Vec ℕ z0 → ℕ\np nil = z0\n",
            "abbrev pub p : Vec ℕ z0 → ℕ\np nl = z0\n",
            "abbrev pub p : ℕ × ℕ → ℕ → ℕ\np (zero, n) z0 = n\np (a, b) (suc m) = m\n",
            "abbrev pub p : ℕ × ℕ → ℕ\np = λ (zer0 , b). b\n",
            "abbrev pub p : ℕ × ℕ → ℕ\np = λ (zero, n). n\n",
            "abbrev pub p : ℕ × ℕ → ℕ\np = λ (zero, n). n\n",
            "abbrev pub p : ℕ × ℕ → ℕ\np = λ q. let (zero, n) = q in n\n",
            "abbrev pub p : ℕ → ℕ → ℕ\np = λ zero. elim [ z0 ↦ z0 | suc zero ↦ z0 ]\n",
            "abbrev pub p : ℕ → ℕ → ℕ\np z0 zero = z0\np (suc zero) m = m\n",
            "abbrev pub p : ℕ → ℕ\np = elim [ z0 ↦ z0 | suc (n → zero) ↦ n ]\n",
            "abbrev pub p : ℕ → ℕ\np = elim [ z0 ↦ z0 | suc zero ↦ z0 ]\n",
            "abbrev pub p : ℕ → ℕ\np = elim [ z0 ↦ z0 | suc zero ↦ z0 ]\n",
            "abbrev pub p : ℕ → ℕ\np = elim [ z0 ↦ z0 | suc zero ↦ z0 ]\n",
            "abbrev pub p : ℕ → ℕ\np = elim [ z0 ↦ z0 | suc zero ↦ z0 | suc (suc n) ↦ n ]\n",
            "abbrev pub p : ℕ → ℕ\np = elim [ z0 ↦ z0 | suc zero ↦ z0 | suc (suc n) ↦ n ]\n",
            "abbrev pub p : ℕ → ℕ\np = elim [ zero ↦ z0 | suc n ↦ z0 ]\n",
            "abbrev pub p : ℕ → ℕ\np = elim [ zero ↦ zero | suc z0 ↦ zero ]\n",
            "abbrev pub p : ℕ → ℕ\np = λ zero. let zero = z0 in zero\n",
            "abbrev pub p : ℕ → ℕ\np n = elim n [ z0 ↦ z0 | suc z0 ↦ z0 | suc (suc zero) ↦ z0 ]\n",
            "abbrev pub p : ℕ → ℕ\np n = elim n [ z0 ↦ z0 | suc zero ↦ z0 ]\n",
            "abbrev pub p : ℕ → ℕ\np n = go n\n  where\n    go : ℕ → ℕ\n    go zero = z0\n",
            "abbrev pub p : ℕ → ℕ\np n = let k = n in elim k [ z0 ↦ z0 | suc zero ↦ z0 ]\n",
            "abbrev pub p : ℕ → ℕ\np succ = z0\n",
            "abbrev pub p : ℕ → ℕ\np z0 = z0\np (suc Zero) = z0\n",
            "abbrev pub p : ℕ → ℕ\np z0 = z0\np (suc zero) = z0\n",
            "abbrev pub p : ℕ → ℕ\np zer0 = z0\n",
            "abbrev pub p : ℕ → ℕ\np zero = z0\n",
            "abbrev pub p : ℕ → ℕ\np zero = z0\n",
            "abbrev pub p : ℕ → ℕ\np zero = z0\np (suc n) = n\n",
            "abbrev pub p : ℕ → ℕ\np zero = z0\np n = n\n",
            "abbrev pub p : ℕ → ℕ\np zeros = g\n  where\n    g : ℕ\n    g = suc zeros\n",
            "abbrev pub p : ℕ → ℕ\np zeros = suc zeros\n",
            "abbrev pub zero : ℕ\nzero = z0\n\nabbrev pub p : ℕ → ℕ\np = elim [ z0 ↦ z0 | suc zero ↦ z0 ]\n",
            "an abbreviation whose head is its parameter",
            "an abbreviation",
            "an elim of a scrutinee, not flat",
            "an indexed family",
            "another case, under a constructor",
            "another name there",
            "at a function type",
            "at a record type",
            "behind an abstract definition",
            "below",
            "below",
            "below",
            "below, the type under an alias",
            "c0 ↦ c0 | {next} {advised} ↦ c0 | {next} ({next} n) ↦ n"
            "clauses, complete, top",
            "clauses, nested",
            "D",
            "D.diag",
            "diag",
            "diag",
            "dn",
            "elim, complete, nested",
            "exactly one in the first case, with a capital as all have in the second",
            "Fp8 Fp4 : W",
            "from lib.Nat use D, dn\nfrom lib.Nat use diag as c0\n\n",
            "from lib.Nat use W as Wa, up\nfrom lib.Nat use below as c0\n\n",
            "from lib.Nat use W, up\nfrom lib.Nat use below as c0\n\n",
            "from lib.Sh use El, far\n\nabbrev pub p : El ({dear}) × ℕ → ℕ\np r = {lets}n\n"
            "in a tuple of names",
            "in one of the cases that a clause covers",
            "in the list of a call that is not made, which is read all the same",
            "in the tuple of a let",
            "lib.Nat.ℕ.zero",
            "MISSED: a hidden alias",
            "MISSED: a sealed definition that a line unfolds",
            "mod _ (zero : ℕ) where\n  abbrev pub p : ℕ → ℕ\n  p zero = z0\n",
            "mutual\n  pub a : ℕ → ℕ\n  a z0 = z0\n  a (suc n) = b n\n\n  pub b : ℕ → ℕ\n  b z0 = z0\n  b (suc zer0) = {body}\n"
            "mutual\n  pub p : ℕ → El (suc zero) → El zero\n  p z0 r = elim r [ No ↦ Circle | Yes Squar ↦ Squar ]\n  p (suc n) r = q n r\n  pub q : ℕ → El (suc zero) → El zero\n  q z0 r = elim r [ No ↦ Circle | Yes Circl ↦ Circl ]\n  q (suc n) r = p n r\n",
            "MyNat",
            "near a constructor",
            "near one that has fields",
            "near one, and used",
            "near one, and used, in a function of a mutual block",
            "near one, in one alone of the cases that a clause covers",
            "near one, in the tuple of a let",
            "nested in a case",
            "not imported; elim",
            "not imported; one clause",
            "of an abbreviation",
            "one clause",
            "one edit",
            "only an abbreviation of the type",
            "p = λ ((zero, m), n). n",
            "p = λ ((ℕ.zero, m), n). n",
            "p Fp9 = other",
            "p x = let (zero, n) = x in n",
            "p x = let (ℕ.zero, n) = x in n",
            "pub data W : Type 0 where\n  {con}\n  other : W\n\nabbrev pub p : W → W\np other = other\n{clause}\n"
            "pub p : ℕ → ℕ\np z0 = z0\np (suc k) = first_of (assumption, search (p k, λ (r : El zero × ℕ). let (Square, n) = r in n))\n",
            "the constructor in a λ's tuple",
            "the constructor",
            "the constructor, a case missing",
            "the other sort",
            "the same sort",
            "the top of a case",
            "three characters, near two",
            "too dear to compute",
            "too dear, and no name",
            "too dear, in a case, whatever the name",
            "twice",
            "under a module's parameter",
            "under a refused definition",
            "under a λ's variable",
            "up",
            "up",
            "used in the where block alone",
            "used, in a clause",
            "W",
            "W.below",
            "Wa",
            "Wa.below",
            "with a capital, as all the constructors have",
            "with a capital, which one constructor lacks",
            "with a parameter",
            "with no capital, in a case",
            "{warned}"
            "ℕ × ℕ",
            && crate::report::note_kind(it) == Some("variable-like-a-constructor")
            &["dot"],
            &["nil"],
            &["nil"],
            &["none"],
            &["Nothing"],
            &["Squar"],
            &["Square"],
            &["Square"],
            &["Square"],
            &["Square"],
            &["Square"],
            &["Square"],
            &["Square"][..],
            &["x"],
            &["zer0"],
            &["zero", "zero"],
            &["Zero"],
            &["zero"],
            &["zero"],
            &["zero"],
            &["zero"],
            &["zero"],
            &["zero"],
            &["zero"],
            &["zero"],
            &["zero"],
            &["zero"],
            &["zero"],
            &["zero"],
            &["zero"],
            &["zero"],
            &["zero"],
            &["zero"],
            &["zero"],
            &["zero"],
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
            &[],
            &[],
            &format!(
            &format!("abbrev pub p : El ({dear}) × ℕ → ℕ\np r = let (Square, n) = r in n\n"),
            &format!("abbrev pub p : Opt (El ({dear})) → ℕ\np No = z0\np (Yes _) = z0\n"),
            (
            (
            (d.name.clone(), d.status, at)
            (p.status, warnings)
            (p.status, warnings)
            (Status::Admitted, vec![words.to_string()]),
            (told[1].1, &told[1].2[..]),
            )
            )
            ));
            ));
            ),
            );
            .any(|said| said.contains("hiding the opened field `zero`")),
            .collect();
            .collect();
            .count(),
            .filter(|(_, said)| crate::report::is_a_warning(said))
            .filter(|(_, said)| crate::report::is_a_warning(said))
            .filter(|said| crate::report::is_a_warning(said))
            .iter()
            .iter()
            .map(|(_, said)| said.clone())
            .map(|(_, said)| said.clone())
            // (where the name has caught a case before the overlap is met, that is told first)
            abbreviation,
            assert!(c.stopped.is_none(), "{what}: {:?}", c.stopped);
            assert!(catches || words.contains(&says), "{text}: {words}");
            assert_eq!(p_of(text, "z0"), (Status::Admitted, None), "{text}");
            both("p b = elim b [ mk (zero, n) ↦ n ]"),
            deep("p (dp ((zero, m), n)) = n"),
            deep("p b = elim b [ dp ((zero, m), n) ↦ n ]"),
            EK::MissingCases,
            EK::OverlappingClauses,
            EK::OverlappingClauses,
            EK::OverlappingClauses,
            EK::Scope,
            EK::Scope,
            EK::Scope,
            EK::Scope,
            let at = (d.noted.iter())
            let c = run(&format!(
            let c = run(&format!(
            let catches = name == "zero" && words.contains("catch every case that is left");
            let p = c.decls.iter().find(|d| d.name == "p").expect("p");
            let p = c.decls.iter().find(|d| d.name == "p").expect("p");
            let says = format!(
            let warnings: Vec<String> = (p.notes.iter())
            let warnings: Vec<String> = (p.notes.iter())
            let words = p_of(text, name).1.expect(text);
            none,
            none,
            p_at(ty, warned),
            Some("Fp9"),
            Under::All,
            Under::All,
            Under::All,
            Under::All,
            Under::All,
            Under::All,
            Under::All,
            Under::All,
            Under::All,
            Under::All,
            Under::All,
            Under::All,
            Under::All,
            Under::All,
            Under::Field("nil"),
            Under::Field("nil"),
            Under::Field("z0"),
            Under::NotAsZero,
            Under::NotAsZero,
            wrong.push(format!("{what}: {:?}, warned at {:?}", p.1, p.2));
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
            ZERO,
        "abbrev pub p : ℕ → ℕ\np n = let k = n in elim k [ z0 ↦ z0 | suc zero ↦ k ]\n",
        "abbrev pub p : ℕ → ℕ\np zer0 = z0\n",
        "from lib.Sh use El, far\n\nabbrev pub p : El ({dear}) × ℕ → ℕ\np r = let (Square, n) = r in n\n"
        "p (dp ((ℕ.zero, m), n)) = n\np (dp ((suc k, m), n)) = k",
        "p (mk (ℕ.zero, n)) = n\np (mk (suc k, n)) = k",
        "p (ℕ.zero, n) = n\np (suc k, n) = k",
        "p : ℕ → ℕ → ℕ\np (suc n) z0 = n\np zero z0 = z0\np _ _ = z0\n",
        "p : ℕ → ℕ\np (suc (suc n)) = n\np (suc zero) = z0\np z0 = z0\n",
        "p : ℕ → ℕ\np (suc n) = n\np zero = z0\n",
        "p : ℕ → ℕ\np = elim [ suc n ↦ n | zero ↦ z0 ]\n",
        "p : ℕ → ℕ\np x = elim x as (λ _. ℕ) [ suc n ↦ n | zero ↦ z0 ]\n",
        "p = elim [ mk (ℕ.zero, n) ↦ n | mk (suc k, n) ↦ k ]",
        "p = λ (m, n). elim m [ ℕ.zero ↦ n | suc k ↦ k ]",
        "p = λ (other, n). n",
        "p b = elim b [ dp ((ℕ.zero, m), n) ↦ n | dp ((suc k, m), n) ↦ k ]",
        "p b = elim b [ mk (ℕ.zero, n) ↦ n | mk (suc k, n) ↦ k ]",
        "p x = let (m, n) = x in elim m [ ℕ.zero ↦ n | suc k ↦ k ]",
        "pub data C : Type 0 where\n  Red Amber : C\n\nabbrev pub p : C → C\np Red = Amber\n";
        "this pattern binds a variable spelled like a constructor: `zer0` is near `zero`, but matches every `ℕ` here. To match `zero`, write `z0`; for a variable that is not used, write `_`"
        "this pattern binds a variable spelled like a constructor: `zero` matches every `ℕ` here, not only the constructor. To match that, write it behind its type, `ℕ.zero`; to bind a variable, give it another name"
        "{all:?}"
        "{all:?}"
        "{at_zero:?}"
        "{at_zero:?}"
        "{notes:?}"
        "{with_a_field}"
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("= λ ([x] : L). []", &[]),
        ("= λ [x]. []", &["[x]"]),
        ("[[]] = []", &["[[]]"]),
        ("[x] = []", &["[x]"][..]),
        ("a clause", p_of("p (zero, n) = n")),
        ("a clause's field", both("p (mk (zero, n)) = n")),
        ("a field hides it", &*field, "ℕ", "ℕ.zero"),
        ("a small constructor", "fp8 : W", "p Fp8 = other", None),
        ("a small variable", "Fp8 : W", "p fp8 = other", None),
        ("a tail elim's field", both("p = elim [ mk (zero, n) ↦ n ]")),
        ("a[i] = []", &[]),
        ("far", "Fp8 : W", "p Xs = other", None),
        ("l = let [x] = l in l", &["[x]"]),
        ("not imported", NOT_AS_ZERO, "ℕ", "ℕ.zero"),
        ("one", "A : W", "p B = other", None),
        ("p Y = Red\n", &[]),
        ("p Yellow = Red\n", &["Yellow"][..]),
        ("p yellow = Red\n", &[]),
        ("p Yellow = Yellow\n", &[]),
        ("p Γ' = Red\n", &[]),
        ("the type under an alias", alias, "Nat", "Nat.zero"),
        ("two", "U8 : W", "p U9 = other", Some("U9")),
        ("used", "Fp8 : W", "p Fp9 = Fp9", None),
        ("«[x]» = []", &[]),
        ("ℕ × ℕ", "p = λ (zero, n). n", "p = λ (ℕ.zero, n). n"),
        (p.status, first.map(|e| e.words().into_owned()))
        (p.status, warnings)
        (p.status, warnings)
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
        .collect()
        .collect();
        .filter(|(at, _)| at.text(&text) == "zero")
        .map(|(_, said)| said.as_str())
        .map(|d| {
        // (a tuple in a tuple)
        // (the declaration of `zero` is refused, since a `use` line brings that name, and hides the constructor all the same)
        // (why the other roads' advice is not given here)
        1,
        ["zero"],
        admitted_and_warned(&[("the signature's own name", Under::All, text, &[])]);
        admitted_and_warned(&[(last, Under::All, &format!("{colors}{last}"), at)]);
        admitted_and_warned(&[(what, Under::All, &text, at)]);
        admitted_and_warned(&[(what, Under::All, &with(con, clause), at.as_slice())]);
        all.into_iter().flat_map(|it| it.2).count()
        all.iter().all(|(_, status, _)| *status == Status::Admitted),
        all.iter().flat_map(|(.., at)| at).collect::<Vec<_>>(),
        assert!(c.stopped.is_none(), "{body}: {:?}", c.stopped);
        assert!(c.stopped.is_none(), "{body}: {:?}", c.stopped);
        assert!(said.contains("the empty list is written `[]`"), "{said}");
        assert!(warnings[0].contains(&says), "{what}: {}", warnings[0]);
        assert!(warnings[0].contains(&says), "{what}: {}", warnings[0]);
        assert!(warnings[0].ends_with(old), "{what}: {}", warnings[0]);
        assert!(words.contains("catch every case that is left"), "{words}");
        assert!(words.contains("for the constructor write `"), "{words}");
        assert!(words.contains("take out all but one"), "{text}: {words}");
        assert_eq!(
        assert_eq!(
        assert_eq!((status, warnings.len()), (Status::Admitted, 1), "{what}");
        assert_eq!((status, warnings.len()), (Status::Admitted, 1), "{what}");
        assert_eq!((status, warnings.len()), (Status::Admitted, 1), "{what}");
        assert_eq!(at, "zero", "{text}");
        assert_eq!(both(followed), (Status::Admitted, Vec::new()), "{followed}");
        assert_eq!(deep(followed), (Status::Admitted, Vec::new()), "{followed}");
        assert_eq!(followed, (Status::Admitted, Vec::new()), "{what}");
        assert_eq!(followed, (Status::Admitted, Vec::new()), "{what}");
        assert_eq!(p.errors.first().map(|e| &e.kind), Some(&kind), "{what}");
        assert_eq!(p.status, Status::Rejected, "{what}");
        assert_eq!(p_at(ty, refused).0, Status::Rejected, "{refused}");
        assert_eq!(p_of(followed), (Status::Admitted, Vec::new()), "{followed}");
        at_zero
        at_zero
        c.decls[0].notes[0].1,
        check_with(&entry, "lib.App", &mut resolve, opts)
        crate::report::note_kind(said),
        crate::report::note_kind(words),
        first("p : ℕ → ℕ → ℕ\np (suc n) m = n\np _ zero = z0\n"),
        for name in ["zero", "zer0"] {
        format!(
        format!(
        if p.1 != Status::Admitted || p.2 != *at {
        if text != two {
        it.starts_with(crate::report::AT_A_DEAR_TYPE_NOTE)
        let (at, words) = first(text).expect(text);
        let (status, warnings) = p_of("z0 ↦ z0 | suc zero ↦ z0");
        let (status, warnings) = p_of(&format!("c0 ↦ c0 | {next} {con} ↦ c0"));
        let all = warned(&entry(*under, text));
        let all = warned(&entry(Under::All, &block(body)));
        let c = run(&entry(under, text));
        let c = run(&entry(Under::NotAsZero, &text.replace('#', name)));
        let c = run(&entry(Under::NotAsZero, text));
        let c = run(&format!("{head}abbrev pub p : {ty} → ℕ\n{body}\n"));
        let c = run(&format!("{list}{text}"));
        let c = run(&format!("{NOT_AS_ZERO}abbrev pub p : {ty} → ℕ\n{body}\n"));
        let first = c.decls.iter().find_map(|d| d.errors.first());
        let followed = p_of(&format!(
        let followed = p_of(&format!("z0 ↦ z0 | suc {advised} ↦ z0 | suc (suc n) ↦ n"));
        let head = format!("from lib.Nat use ℕ, suc, {ty}, {con}\nfrom lib.Nat use zero as z0\n\n");
        let lets = format!("let ({name}, n) = r in ").repeat(50);
        let mut opts = CheckOptions::on(stack);
        let mut resolve = MemoryModules(map);
        let old = "write it behind its type, `ℕ.zero`; to bind a variable, give it another name";
        let p = all.iter().find(|(name, ..)| name == "p").expect("p");
        let p = c.decls.iter().find(|d| d.name == "p").expect("p");
        let p = c.decls.iter().find(|d| d.name == "p").expect("p");
        let p = c.decls.iter().find(|d| d.name == "p").expect("p");
        let p = c.decls.iter().find(|d| d.name == "p").expect("p");
        let p = c.decls.iter().find(|d| d.name == "p").expect("p");
        let p_of = |cases: &str| {
        let p_of = |cases: &str| {
        let said = format!("{:?}", c.decls[1]);
        let says = format!("write it behind its type, `{advised}`;");
        let says = format!("write it behind its type, `{advised}`;");
        let text = format!(
        let text = format!("from lib.Sh use Circle, Opt, No, Yes, El, far\n\n{text}");
        let told = warned(&format!("{list}p : L → L\np {clause}\n"));
        let warnings: Vec<String> = (p.notes.iter())
        let warnings: Vec<String> = (p.notes.iter())
        let words = p_of(text, "other").1.expect(text);
        matches!(&notes[..], [one] if one.1.contains("not only the constructor")),
        None
        opts.limits = steps.map_or(opts.limits, |most| opts.limits.with_max_steps(most));
        p.errors.first().map(|e| {
        panic!("{:?}", p.notes)
        run(&entry(Under::All, &text)).decls[0].steps.elaboration
        said,
        Some("variable-like-a-constructor")
        Some("variable-like-a-constructor")
        Under::All => format!("{ALL}{text}"),
        Under::Field(name) => format!("{ALL}open both use first as {name}\n\n{text}"),
        Under::NotAsZero => format!("{NOT_AS_ZERO}{text}"),
        Under::NotAsZero,
        with_a_field.contains("take out all but one"),
        ZERO,
        }
        }
        }
        })
        })
        };
        };
    (c.decls.iter())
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
    // (a tuple inside a case's field: the function that binds the names calls itself, and must go on saying where the pattern stands)
    // (all that is said of a `mutual` block stands in its first member's report)
    // (at a limit that the text just meets, it is admitted)
    // (near no constructor, at a type whose constructors all begin with a capital)
    // (the exact spelling in a later case goes before a capital in an earlier one)
    // (the name where a later clause has a constructor; and no constructor that takes a field)
    // A tuple in a CLAUSE or a CASE can hold a constructor, so there the warning says to write it behind its type, as on every other road. (The names
    // of a case's field that holds names alone are bound by the same function as a λ's.) And that can be followed.
    // what it says to write
    /// [`ALL`]
    /// [`ALL`], and an opened field of this name, which hides the constructor
    /// [`NOT_AS_ZERO`]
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
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ];
    admitted_and_warned(&[
    admitted_and_warned(&[
    admitted_and_warned(&[
    admitted_and_warned(&[
    admitted_and_warned(&[
    admitted_and_warned(&[
    admitted_and_warned(&[("no bare constructor", Under::All, fields, &[])]);
    All,
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(c.stopped.is_none(), "{entry}: {:?}", c.stopped);
    assert!(dashes.contains("behind its type, `B.«--»`"), "{dashes}");
    assert!(later.contains("`zer0` names no constructor"), "{later}");
    assert!(matches!(&notes[..], [one] if told(&one.1)), "{notes:?}");
    assert!(near.contains("take out all but one"), "{near}");
    assert!(numbered.contains("`«0»` matches every `B`"), "{numbered}");
    assert!(passes(&text, least.expect("a limit that serves")));
    assert!(said.contains("for the constructor write `Fp8`"), "{said}");
    assert!(steps("Square") <= steps("square") + 8_300);
    assert!(tie.notes[0].1.contains("`Fp9` is near `Fp8`"), "{tie:?}");
    assert!(wrong.is_empty(), "{}", wrong.join("; "));
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!([warnings("a zer0"), warnings("z0")], [0, 1]);
    assert_eq!(at_zero.len(), 2, "{:?}", p.notes);
    assert_eq!(first("p : ℕ → ℕ\np (suc n) = n\np other = z0\n"), None);
    assert_eq!(p.status, Status::Rejected);
    Field(&'static str),
    for (clause, at) in [
    for (last, at) in [
    for (ty, warned, refused) in [
    for (what, (status, warnings)) in [
    for (what, con, clause, at) in rows {
    for (what, head, ty, advised) in [
    for (what, head, ty, con, next, advised) in [
    for (what, text, at) in [
    for (what, under, text, at) in rows {
    for (what, under, text, kind) in [
    for followed in [
    for followed in [
    for followed in [
    for text in [
    for text in ["p : L\np = [ ]\n", "p : L → L\np [ ] = []\n"] {
    for text in [clauses, two, block, cases, motive, inferred] {
    for text in [pun, &pun.replace("p {Fp9}", "p {Fp9 = Fp9}")] {
    let [(_, said)] = &p.notes[..] else {
    let abbreviation = "from lib.Nat use MyNat, suc\nfrom lib.Nat use zero as z0\n\n";
    let alias = "from lib.Nat use ℕ as Nat, suc\nfrom lib.Nat use zero as z0\n\n";
    let all = warned(&entry(ZERO, text));
    let at_zero: Vec<&str> = (p.notes.iter())
    let block = "mutual\n  q : ℕ → ℕ\n  q z0 = z0\n  q (suc n) = p n\n  p : ℕ → ℕ\n  p # = z0\n  p (suc n) = q n\n";
    let block = |body: &str| {
    let both = |body: &str| over("Both", "mk", body);
    let c = run("from lib.Nat use ℕ, zero\n\np : ℕ → ℕ\np suc = zero\np zero = zero\n");
    let c = run(&entry(
    let c = run(&text);
    let c = run(&text);
    let c = run(entry);
    let cases = "p : ℕ → ℕ\np k = elim k [ suc z0 ↦ z0 | # ↦ z0 | suc (suc n) ↦ n ]\n";
    let clauses = "p : ℕ → ℕ\np # = z0\np (suc n) = n\n";
    let colors =
    let dashes = crate::report::like_a_constructor_note("--", "B");
    let dear = format!("far {}zero{}", "(suc ".repeat(16), ")".repeat(16));
    let deep = |body: &str| over("Deep", "dp", body);
    let entry = entry.to_string();
    let field = format!("{ALL}open both use first as zero\n\n");
    let fields = "pub data B : Type 0 where\n  Box : ℕ → B\n\nabbrev pub p : B → ℕ\np Other = z0\n";
    let first = |text: &str| run(&entry(Under::All, text)).decls.remove(1);
    let first = |text: &str| {
    let inferred = "abbrev at : {A : Type 0} → A → (A → ℕ) → ℕ\nat a f = f a\n\n\
    let later = "from lib.Sh use Rev\n\nabbrev pub p : (n : ℕ) → Rev n → ℕ\np (suc (suc k)) r = z0\np n Square = z0\n";
    let later = words("p : ℕ → ℕ → ℕ\np zero zer0 = z0\np zero z0 = z0\n");
    let least = (1..40).map(|k| 100 * k).find(|most| passes(&small, *most));
    let list = "data L : Type 0 where\n  [] : L\n\n";
    let map = Map::from_iter(modules.map(|(name, text)| (name.to_string(), text.to_string())));
    let modules = [("lib.Nat", NAT), ("lib.Sh", SH)];
    let motive = "p : ℕ → ℕ\np k = elim k as (λ _. ℕ) [ suc z0 ↦ k | # ↦ k | suc (suc n) ↦ n ]\n";
    let mut wrong = Vec::new();
    let near = words("p : ℕ → ℕ\np zer0 = z0\np zer0 = z0\n");
    let none = Under::Field("none");
    let notes = run(&entry(Under::All, &text)).decls.remove(0).notes;
    let notes = run(&entry(Under::All, later)).decls.remove(0).notes;
    let numbered = crate::report::like_a_constructor_note("0", "B");
    let over = |ty: &str, con: &str, body: &str| {
    let overlap = first(&with("Fp8 : W", "p Fp9 = other\np Fp8 = other"));
    let p = c.decls.iter().find(|d| d.name == "p").expect("p");
    let p = c.decls.iter().find(|d| d.name == "p").expect("p");
    let p_at = |ty: &str, body: &str| {
    let p_of = |body: &str| p_at("ℕ × ℕ", body);
    let p_of = |text: &str, name: &str| {
    let passes = |text: &str, most| run_under(&entry(Under::All, text), Some(most)).accepted();
    let pun = "pub data W : Type 0 where\n  Fp8 : W\n\npub data P : W → Type 0 where\n  c : P Fp8\n\nabbrev pub p : {Fp9 : W} → P Fp9 → W\np {Fp9} y = Fp8\n";
    let rows = [
    let said = overlap.errors[0].words();
    let small = text.replace("Square", "square");
    let steps = |name: &str| {
    let text = "mutual\n  pub a : ℕ → ℕ\n  a z0 = z0\n  a (suc zero) = b zero\n\n  pub b : ℕ → ℕ\n  b z0 = z0\n  b (suc n) = a n\n";
    let text = entry(
    let text = entry(ZERO, "abbrev pub p : ℕ → ℕ\np zero = z0\n");
    let text = format!(
    let tie = first(&with("Fp8 Fp4 : W", "p Fp9 = other"));
    let told = |it: &str| {
    let two = "p : ℕ → ℕ → ℕ\np (suc n) z0 = n\np # z0 = z0\np z0 z0 = z0\np n m = n\n";
    let warnings = |body| {
    let with = |con: &str, clause: &str| {
    let with_a_field = c.decls[0].errors[0].words();
    let words = "this pattern binds a variable spelled like a constructor: `zero` matches every `ℕ` here, not only the constructor. To match that, bind another name here and take it apart with `elim`, or write clauses, with the pattern `ℕ.zero`; to bind a variable, give it another name. (The pattern of a λ or a `let` matches no constructor.)";
    let words = |text: &str| p_of(text, "").1.expect(text);
    match under {
    NotAsZero,
    run_under(entry, None)
    use crate::elab::error::ElabErrorKind as EK;
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A pattern's variable that is spelled like a constructor of the type that it is matched at draws a warning, and the text is admitted, unless the variable catches cases.
/// `[x]` is a name, and `[ ]` a system: whoever meant a list is told.
/// `elim` that is a split of the function; an `elim` that is none, flat and not flat; a tuple pattern.
/// `let`'s name, which are no patterns; at an abstract definition. AND WHAT IT MISSES: an alias that is hidden, which is spelled like no
/// `zero` is imported as `z0` alone.
/// A near spelling of a constructor that a bare word can match, by a variable that is not used.
/// A short name is near a constructor only if both begin with a capital.
/// All is imported, the constructor `zero` under two names.
/// Behind the type's name, also where that is an `as` name (until then behind the type's whole path).
/// constructor.
/// Each road on which the elaborator binds a pattern's variable: one clause of variables alone; the clause compiler's leaf, for clauses and for an
/// Eight texts that antt refused before the warning came stay refused, by the same kind of error. (It passes without the warning too: it pins them.)
/// In a lone clause of variables the type is computed too.
/// in the same clause that catches nothing, is not.
/// In the tuple pattern of a λ or a `let` the constructor cannot be written in the variable's place: such a pattern holds names, `_` and tuples alone. So
/// It goes by the names that the type's constructors were declared with, whatever the file imports: a constructor that is imported under another
/// name alone; of an indexed family; of that very sort of a `mutual` declaration, and not of the other.
/// No warning: where the name is the constructor; at another type; of a hypothesis's name, which is matched at nothing; of a plain λ's and a plain
/// Of each declaration of `entry`: its name, its status, and the text at the place of each of its warnings.
/// On a refused declaration whose elaboration came as far as the variable, the warning stands beside the scope checker's note, which says what hides
/// The advice can be followed where the constructor is spelled like a definition that antt derives for the type, too: in a pattern the constructor comes first.
/// The advice can be followed. Under each header the warning names the constructor behind its type, as the type can be written there. With just that in
/// The declaration `p` of each text is admitted, with a warning at each of these names, in the order of the text. Every row that fails is named.
/// The header that a row's text stands under.
/// The matched type is seen through definitions that unfold there, by looking alone: an abbreviation, an abbreviation of one, one with a parameter.
/// the name. (This text is refused for naming its scrutinee in a case.)
/// the pattern's place, in a match that is complete if it is the constructor, the text is admitted with no warning.
/// The type is computed, within a budget of steps.
/// The words, whole, and their kind.
/// there the warning says what can be written instead, and each thing that it says to write is admitted.
/// Types that a computation gives.
/// What a later member of a `mutual` block uses is a variable too.
/// Where such a variable catches the cases that those above leave, the text is refused, and told how to write the constructor. Another name, or a name
/// Where such a variable takes all that a later clause matches, the refusal names it, and what it says to write is admitted.
const ALL: &str = "from lib.Nat use ℕ, zero, suc, Pair, both, MyNat, MyNat2, Sealed, Locked, Same, Pick, Vec, nil, cons, Empty, Tree, leaf, node, Forest, none, more\nfrom lib.Nat use zero as z0\n\n";
const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub record Pair : Type 0 where\n  pub first : ℕ\n  pub second : ℕ\n\nabbrev pub both : Pair\nboth = record { first = suc zero; second = zero }\n\nabbrev pub MyNat : Type 0\nMyNat = ℕ\n\nabbrev pub MyNat2 : Type 0\nMyNat2 = MyNat\n\npub Sealed : Type 0\nSealed = ℕ\n\nunfoldable pub Locked : Type 0\nLocked = ℕ\n\nabbrev pub Same : Type 0 → Type 0\nSame A = A\n\nabbrev pub Pick : ℕ → Type 0\nPick = elim [ zero ↦ ℕ | suc n ↦ Pair ]\n\npub data Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\nabbrev pub Empty : Type 0 → Type 0\nEmpty A = Vec A zero\n\nmutual\n  pub data Tree : Type 0 where\n    leaf : Tree\n    node : Forest → Tree\n  pub data Forest : Type 0 where\n    none : Forest\n    more : Tree → Forest → Forest\n\npub data W : Type 0 where\n  below : W\n  up : W → W\n\npub data D : Type 0 where\n  diag : D\n  dn : D → D\n\npub data Both : Type 0 where\n  mk : ℕ × ℕ → Both\n\npub data Deep : Type 0 where\n  dp : (ℕ × ℕ) × ℕ → Deep\n";
const NOT_AS_ZERO: &str = "from lib.Nat use ℕ, suc, Pair, both\nfrom lib.Nat use zero as z0\n\n";
const SH: &str = "from lib.Nat use ℕ, zero, suc\n\npub data Sh : Type 0 where\n  Circle Square dot : Sh\n\npub data Opt (A : Type 0) : Type 0 where\n  No : Opt A\n  Yes : A → Opt A\n\nabbrev pub El : ℕ → Type 0\nEl zero = Sh\nEl (suc n) = Opt (El n)\n\nabbrev pub Rev : ℕ → Type 0\nRev zero = Opt Sh\nRev (suc n) = Sh\n\nabbrev pub twice : ℕ → ℕ\ntwice zero = zero\ntwice (suc n) = suc (suc (twice n))\n\nabbrev pub none_of : ℕ → ℕ\nnone_of zero = zero\nnone_of (suc n) = none_of n\n\nabbrev pub big : ℕ → ℕ\nbig zero = suc zero\nbig (suc n) = twice (big n)\n\nabbrev pub far : ℕ → ℕ\nfar n = none_of (big n)\n";
const ZERO: Under = Under::Field("zero");
enum Under {
fn a_catch_all_spelled_like_a_constructor_is_refused() {
fn a_list_set_tight_or_empty_is_told() {
fn a_lone_clause_is_warned_at_a_type_that_has_to_be_computed() {
fn a_near_spelling_that_a_later_member_uses() {
fn admitted_and_warned(rows: &[(&str, Under, &str, &[&str])]) {
fn at_a_type_that_a_computation_gives() {
fn beside_the_scope_checkers_note_on_a_refused_declaration() {
fn by_the_declared_names_of_the_constructors_of_the_matched_type() {
fn entry(under: Under, text: &str) -> String {
fn in_the_tuple_of_a_lambda_or_a_let_it_says_what_can_be_written() {
fn it_admits_nothing_that_was_refused() {
fn near_spellings() {
fn on_every_road_that_binds_a_patterns_variable() {
fn run(entry: &str) -> Checked {
fn run_under(entry: &str, steps: Option<u64>) -> Checked {
fn short_names_with_a_capital() {
fn the_refusal_of_the_clauses_behind_it_names_it() {
fn the_words() {
fn through_the_abbreviations_that_the_type_stands_behind() {
fn warned(entry: &str) -> Vec<(String, Status, Vec<String>)> {
fn what_draws_none() {
fn what_it_says_to_write_is_read_as_the_constructor() {
fn what_it_says_to_write_is_read_where_the_constructor_is_spelled_like_a_derived_definition() {
use crate::hash::Map;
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
}
}
}
}
}
