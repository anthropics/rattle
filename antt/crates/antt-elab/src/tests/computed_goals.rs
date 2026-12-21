



























































































































































































































































































































































































































































































































































































































































































                        "{} {} at `{}`: {} | {}",
                        &*part.stated.print(),
                        &part.at.text(&src)[..6.min(part.at.text(&src).len())],
                        (part.computed.as_ref()).map_or("-".into(), |it| it.print().into_text()),
                        part.of,
                        part.place,
                    "(suc ".repeat(k % 5) + "zero" + &")".repeat(k % 5)
                    "Holds (cons {} nil) → ",
                    )),
                    .as_ref()
                    .as_ref()
                    .collect(),
                    .into_iter()
                    .map(|(m, t)| (m.into(), t.into()))
                    .map_or("_".into(), |it| it.print().into_text());
                    .map_or(String::new(), |it| format!(" = {}", said(it)));
                    _ => None,
                    _ => None,
                    crate::elab::error::Related::PartOfTheGoal(part) => Some(format!(
                    crate::message::Part::Term(it) => Some(e.head_of(it).map_or("-".into(), said)),
                " — computed, `Both (cons a nil)` reads {computed}"
                " ℕ".repeat(64)
                "\n    (computed from:\n      {})",
                "`ltb 0 (shut j)` computes no further: `ltb` matches on `shut j`; `ltb 0 m` computes no further: `ltb` matches on `m`",
                "data E (a b : ℕ) : ℕ → Type 0 where\n\nt : (a b : ℕ) (p : E a b 0) (P : E a b 0 → Type 0) → P (coe 0 1 (k. E a b 0) p)\nt a b p P = let F : {definition} in {body}\n"
                "data W ({of_w} : Type 0) : Type 0 where\n\nwide : W{} → ℕ\nwide x = x\n",
                "from lib.Made use Over, Pre, Step, Two, K, By, Of, At, On, Num, none, more, z\nfrom lib.Own use Mine\n\nt : (g h : Over) → {ty}\nt g h = ?\n\nu : (g h : Over) → {ty} → Unit {{0}}\nu g h x = x.0\n\nw : (g : Over) → Pre g.A g.B g.C → Pre g.A g.A g.C\nw g x = x\n\nv : (g : Over) → {long}Pre g.A g.B g.C → ⊥ → {long}Pre g.A g.A g.C\nv g x e = x\n"
                "lib.App.Seq 1 at `done`: code | cons skip (cons (load 1) (cons (guard 2) nil)); {REST}"
                "mod _ (B : Type 0) where\n  data E (A : Type 0) : {indices} → Type 1 where\n\n  t : (xs : L ⊥) (p : E ℕ xs) (P : E ℕ xs → Type 0) → P (coe 0 1 (k. E ℕ xs) p)\n  t xs p P = {body}\n"
                "{name}, {x}: {lines:#?}"
                && said.contains("\nlong terms are shown computed here"),
                && said.contains(fields)
                (e.words().into_owned(), Vec::from_iter(calls).join(" | "))
                )
                ..CheckOptions::on(stack)
                ..CheckOptions::on(stack)
                ..CheckOptions::on(stack)
                .all(|l| l.bytes().all(|b| b == b')')),
                .collect(),
                .into_iter()
                .iter()
                .map(|(m, t)| (m.into(), t.into()))
                .unwrap_or_else(|| panic!("{name}, {x}: {}", g.context_text()));
                // (as a record keeps it)
                files
                folds,
                format!(
                format!(" ({term}{call})")
                heads,
                let call = call
                let calls = sides.chain(found).filter_map(|part| match part {
                let e: ElabError = (bytes_of(e).and_then(|it| value_of(&it))).expect("kept");
                let found = e.message.found().iter().filter(|_| e.sides.is_none());
                let parts = related.filter_map(|it| match it {
                let related = decl(&c, name).errors.iter().flat_map(|e| &e.related);
                let sides = (e.sides.iter()).flat_map(|it| it.expected.iter().chain(&it.actual));
                let term = term
                lines.join("\n      ")
                parts.collect::<Vec<_>>().join("; ")
                parts_of_the_goal: wanted,
                stands.len() > 300 && lines.len() > 1,
                });
                });
              suc (len s) ≡ len s )
              suc (suc (suc (len s))) ≡ len s )
              Unit {0}
              Unit {0}
             data At : ℕ → Type 0 where\n\nl : ℕ → ℕ\nl n = n\n\nr : ℕ → ℕ\nr n = n\n\nabbrev f : ℕ → ℕ → ℕ\nf zero n = n\n\
             f (suc k) n = pick (ltb n 2) (f k (l n)) (f k (r n))\n\n";
            !goal(&c, name).contains("computed"),
            !said(name).contains("computed, the type") && !said(name).contains("shown computed"),
            "",
            "(`…` marks what is left out, so a form that holds it does not paste back. A hole further in shows more; `antt report` has the stated and the computed type, up to {GOAL_CAP} bytes each)
            "(cons zero ".repeat(items),
            "(let k = g in record { g : Type 0; c : Pre k.A k.B k.C })",
            "(suc ".repeat(depth),
            ")".repeat(depth),
            ")".repeat(items),
            ".before".repeat(depth - 1)
            "\n    (`s` is not in scope at this hole, so this text does not paste back. An implicit argument can be bound in the clause first)"
            "\n    (computed from: Pick {wide} (Row s hundred))\n    (unfolded:\n"
            "\n{name}' : {binders} → {computed}\n{name}' {variables} = {name} {variables}\n"
            "\n{name}' :\n    {}\n{name}' = {name}\n",
            "a",
            "abbrev Pick : L ℕ → Type 0 → Type 0\nPick s X = X\n\np : Pick {} (zero < suc zero)\np = ?\n",
            "abbrev Wide : L ℕ → Type 0\nWide s = {}(len s ≡ len s)\n\ne : (s : L ℕ) → Wide s\ne = ?\n",
            "At (none, none) none (yes none)",
            "At (none, none) none (yes none)",
            "b",
            "Bool | on (plain nat = plain (nat)) .Ty",
            "c",
            "data Holds : L ℕ → Type 0 where
            "e",
            "get 3 {table} (put 2 {table} (even (mul 900 900)) (zero , (zero , (true , ({last} , tt))))) ≡ zero"
            "L (Mine = on (sig.result) .Ty) | Prim.Unit0",
            "lib.App",
            "lib.App.Seq 1 at `done`: cons (seq skip (load 1)) nil | -",
            "lib.App.Seq 1 at `step 1`: rest {A = Cmd} ?0 | -",
            "on (plain record {Ty = ?1} = plain (record {Ty = ?1})) .Ty | Type0",
            "on (plain record {Ty = ℕ × ℕ} = plain (record {Ty = ℕ × ℕ})) .Ty",
            "record Box (A : Type 0) : Type 0 where
            "record { a : Pre g.A g.B g.C; b : ⊥ }",
            "record {a : Pre ‹g..›; b : ⊥}",
            "record {g as g' : Type 0; c : Pre ‹g..›}",
            "t : (i j : 𝕀) (a b : ℕ) (G : ([ i = 0 ] → {rest}) → Type 0) → {stated}\nt i j a b G = ?\n"
            "wp (seq (guard i) (load 0)) s (λ s'. len s' ≡ len s)  (computed: when (ltb i 2) (0 < len s × suc (len s) ≡ len s))  {waits}"
            "{computed}\n    (computed from:\n      {})",
            "{computed}\n    (computed from:\n      {})",
            "{display}\n    {stated_in_lines}\n    (unfolded:\n      {unfolded})\n    {}",
            "{display}\n    {stated_in_lines}\n    {}",
            "{lines:#?}"
            "{lines:#?}"
            "{LONG}r : ℕ → L ℕ\nr zero = nil\nr (suc n) = let p : ℕ → Long (r n) = {body} in nil\n"
            "{name}: {:?}",
            "{name}: {:?}",
            "{name}: {lines:#?}"
            "{name}: {said}"
            "{name}: {said}"
            "{name}: {said}"
            "{name}: {}",
            "{shown}"
            "{THREE}
            "{THREE}
            "{types}abbrev Keep : {{A : Type 0}} → A → ℕ → Type 0
            "{}",
            "{}\n    (computed from: (s : L ℕ) → Wide s)",
            "ℕ | -",
            "ℕ | -",
            "ℕ | lib.Own.Up1",
            "ℕ | Loc (_) (A)",
            "ℕ | on (sig.result = ref (plain nat)) .Ty",
            "ℕ | Shut",
            "ℕ | Shut",
            && !it.contains(antt_text::show::NOT_REACHED)),
            && !shown.contains('…'),
            && !text.contains("normal form not shown"),
            && !u.contains("get"),
            && lines[mark + 1..]
            && named.contains("(…)")
            && named.ends_with(')'),
            && said("long").contains("\nlong terms are shown computed here"),
            && short.contains(written)
            && short.ends_with(&format!(
            && shown.contains(" (cons 0 nil))))) (Row s hundred))\n    (unfolded:\n"),
            && shown.contains(") (Row s hundred))\n    (unfolded:\n")
            && shown.contains(")\n    (unfolded:\n      Boxed record {ℓ : ℕ} × "),
            && shown.contains(antt_text::show::NOT_REACHED)
            && shown.ends_with(&last("`unfolded:`")),
            && shown.len() < line.len() + 300 + 6 * by_shape(&c, "w").len(),
            && t.ends_with(LINE),
            && text.contains("\n    × ")
            && text.contains("does not paste back")
            && text.contains("does not paste back"),
            &format!(
            &format!("Bool | {REFERENCE}"),
            &format!("ℕ | {REFERENCE}"),
            &format!("ℕ | {REFERENCE}"),
            &g.goal.as_ref().expect("a type").glued,
            &mut MemoryModules(Default::default()),
            &src,
            ("argument", "(w : ℕ)", "w"),
            ("b", "(p : ℕ × L ℕ) (i : ℕ)", "p i"),
            ("bare", "(n : ℕ)", "n"),
            ("beyond", "(b : Bool) (k : ℕ) (s : L ℕ)", "b k s"),
            ("body", "(n : ℕ)", "n"),
            ("both", "(b : Bool) (s : L ℕ)", "b s"),
            ("by-cases", "(b : Bool) (s : L ℕ)", "b s"),
            ("down", "(l : L ℕ) (i : ℕ)", "l i"),
            ("held", "(b : Bool) (s : L ℕ)", "b s"),
            ("left", "(n : ℕ)", "n"),
            ("lib.Made", made),
            ("lib.Made.Inner", "pub data D : Type 0 where\n"),
            ("made", "(b : Bool) (m : ℕ) (s : L ℕ)", "b m s"),
            ("made", "(q : ℕ × L ℕ) (v i : ℕ)", "q v i"),
            ("middle", "(b : Bool) (s : L ℕ)", "b s"),
            ("named", "(p : ℕ × L ℕ) (i : ℕ)", "p i"),
            ("none", "(p : ℕ × ℕ)", "p"),
            ("own", "(s : L ℕ) (b : Bool)", "s b"),
            ("part", "(b : Bool) (m : ℕ) (s : L ℕ)", "b m s"),
            ("second", "(b : Bool) (s : L ℕ)", "b s"),
            ("through", "(b : Bool) (m : ℕ) (s : L ℕ)", "b m s"),
            ("twice", "(c : Call) (i : ℕ)", "c i"),
            ("within", "(b : Bool) (s : L ℕ)", "b s"),
            (g.stated_lines.as_ref()).unwrap_or_else(|| panic!("{items}: {}", goal(&c, "p"))),
            (goal, decl(&c, "u").errors[0].words().into_owned())
            )
            )
            )) && !shown.contains('…'),
            )),
            ),
            ),
            );
            );
            );
            );
            ..CheckOptions::on(stack)
            ..CheckOptions::on(stack)
            ..on
            ..TextRoom::default()
            .all(|e| e.ty_lines.is_none())
            .all(|l| l.len() <= crate::report::BY_SHAPE.width),
            .all(|l| l.len() <= crate::report::BY_SHAPE.width),
            .any(|l| l.contains("T (not (ltb 0 (len s))) →")),
            .collect()
            .collect::<String>()
            .collect::<Vec<_>>()
            .context
            .count()
            .count(),
            .filter(|k| lines[*k].contains('…'))
            .filter(|l| l.len() - l.trim_start().len() == n && l.trim_start() == text)
            .is_some_and(|l| l.len() > room.width && l.ends_with("→ Holds s")),
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .map(str::to_string)
            .map(|k| {
            .map(|p| format!("{}.{}", p.variable, p.labels.join(".")));
            .matches("is not in scope at this hole, so this text does not paste back")
            .next()
            // (two types whose prints are cut before they differ)
            ["waited", "inside", "two", "within", "outside"].map(|name| {
            allow_holes: true,
            allow_holes: true,
            allow_holes: true,
            assert!(
            assert!(!far_apart.contains("are identical"), "{far_apart}");
            assert!(apart.contains("`Pre g.A g.A g.C`"), "{apart}");
            assert_eq!(squeezed(&lines.join(" ")), squeezed(stands), "{name}, {x}");
            at: FaultAt::NoCallShown,
            cache: Some(Cache { dir, threads: 0 }),
            crate::session::Status::Admitted,
            crate::session::Status::Admitted,
            d.errors
            d.errors
            d.errors[0].message.to_string()
            d.status,
            d.status,
            declaration: String::new(),
            false => check_with(&src, "lib.App", modules, options),
            felt: record.is_some_and(|g| g.felt_the_limit),
            files
            format!(
            format!(
            format!("(cons {number} {tail})")
            format!("(cons {number} {tail})")
            goal(&c, name)
            goal: r.goals[0].clone(),
            is_whole(&c, name) && !lines.iter().any(|l| l.contains('…')),
            last("`computed from:` and `unfolded:`")
            last("`computed from:`")
            let (src, mut none) = (format!("{PRE}{WALK}"), MemoryModules(Default::default()));
            let apart = decl(&c, "w").errors[0].words();
            let app = format!(
            let below = k - 1;
            let c = check_with(&app, "lib.App", &mut below, options);
            let c = check_with(&src, "lib.App", &mut none, options);
            let c = check_with(&src, "lib.App", &mut own, options);
            let c = crate::session::check_file(&src, stack);
            let cut = format!("cut : After {long} true → After {long} false\ncut x = x\n");
            let d = c.decls.iter().find(|d| d.name == "t").expect("t");
            let e = (g.context.iter().find(|e| e.name == *x)).expect("a line");
            let far_apart = decl(&c, "v").errors[0].words();
            let files = [("lib.Made", made), ("lib.Own", own)];
            let goal = crate::report::goal_text(&decl(&c, "t").goals[0]);
            let lines = (e.ty_lines.as_ref())
            let long = "(ANameThatFillsAPrintWithinAHundredLayersOfItsOwnApplication ".repeat(100);
            let long = "Pre g.A g.B g.C × ".repeat(200);
            let long = format!("{long}ℕ{}", ")".repeat(100));
            let mut below = MemoryModules(
            let mut own = MemoryModules([("lib.Own".into(), own.into())].into_iter().collect());
            let names = "stated hidden matched stuck near far sealed product blank two listed inside passed cut wide many";
            let number = (0..n % 3).fold("zero".to_string(), |m, _| format!("(suc {m})"));
            let number = (0..n % 3).fold("zero".to_string(), |m, _| format!("(suc {m})"));
            let of = |e: &ElabError| {
            let of_each = (names.split(' ')).flat_map(|name| decl(&c, name).errors.iter().map(of));
            let of_w = Vec::from_iter((0..64).map(|k| format!("A{k}"))).join(" ");
            let options = CheckOptions {
            let options = CheckOptions {
            let options = CheckOptions {
            let own = "mod Own {ℓ} where\n\npub data Up : Type ℓ where\n";
            let src = format!("from lib.Own {{1}} use Up\n\n{PRE}{TYPES}\n{cut}\n{wide}");
            let stands = &e.ty.as_ref().expect("a type").glued;
            let wide = format!(
            lets += &format!("let a{k} : T{k} = (a{below} , a{below}) in ");
            limits: steps.map_or(on.limits, |n| on.limits.with_max_steps(n)),
            lines.join("\n      ")
            lines.join("\n      ")
            lines.join("\n    ")
            lines.join("\n    ")
            lines.len() <= crate::report::BY_SHAPE.lines && balanced(lines),
            lines.len() > 1 && lines.iter().all(|l| l.len() <= room.width),
            list(n)
            list(n)
            of: format!("lib.App.{of}"),
            of_each.unzip::<_, _, Vec<_>, Vec<_>>()
            options,
            place,
            REFERENCE,
            REST,
            reused: r.reused,
            rows(n)
            said(name)
            said.contains(computed)
            said.contains(computed) && !said.contains("cons a") && !said.contains("was searched"),
            said.contains(computed) && said.contains("\nlong terms are shown computed here"),
            shown.ends_with(&format!(
            Some(
            Some("`ltb 0 (shut k)` computes no further: `ltb` matches on `shut k`"),
            Some("`when (p x) (all p xs)` computes no further: `when` matches on `p x`"),
            Some("`when x ℕ` computes no further: `when` matches on `x`"),
            Then::Argument { term, call } => {
            Then::Field(label) => format!(" .{label}"),
            tree(conclusion)
            tree(deep)
            tree(hypothesis),
            true => check_with_fault(&src, "lib.App", modules, options, fault),
            types += &format!("abbrev T{k} : Type 0\nT{k} = T{below} × T{below}\n\n");
            whole,
            }
            })
            })
            };
            };
            };
            };
            × suc (suc (len s)) ≡ len s ))
            × suc (suc (suc (suc (len s)))) ≡ len s ))))
          len s ≡ len s
          × 2 < suc (suc (len s))
          × 3 < suc (suc (len s))
          × suc (suc (len s)) ≡ suc (suc (len s)) )
          × Unit {0}
         abbrev behind : ℕ → ℕ\nbehind zero = add hid {big}\nbehind (suc n) = suc (behind n)\n\
         abbrev dear : ℕ → ℕ\ndear zero = {big}\ndear (suc n) = suc (dear n)\n\
         abbrev get : L (ℕ × ℕ) × ℕ → ℕ\nget rows = (hd rows.0).0\n\
         abbrev hd : L (ℕ × ℕ) → ℕ × ℕ\nhd nil = (zero, zero)\nhd (cons p ps) = p\n\
         abbrev spin : ℕ → ℕ → ℕ\nspin zero m = m\nspin (suc n) m = spin n m\n\
         abbrev spin : ℕ → ℕ → ℕ\nspin zero m = m\nspin (suc n) m = spin n m\n\
         data At (k : ℕ) : L ℕ → Type 0 where\n  at : At k {wide}\n\n\
         data Tag : L ℕ → Type 0 where\n  tag : (l : L ℕ) → Tag l\n\
         f : (k : ℕ) (i : 𝕀) → L ℕ [ i = 0 ↦ {wide} | i = 1 ↦ nil ]\nf k i = ?\n"
         g : (n : ℕ) → dear (suc n) ≡ dear n\ng n = ?\n\
         g : (n : ℕ) → spin {rounds} n ≡ len (cons zero nil)\ng n = ?\n"
         g : (p : ℕ × ℕ) → get (cons p nil, spin {rounds} zero) ≡ len (cons zero nil)\ng p = ?\n"
         h : (k : ℕ) → ℕ\nh k = let (a, b) : L ℕ × L ℕ = keep ({wide}, {wide}) (keep {wide} {wide}) in ?\n\n\
         hid : ℕ\nhid = zero\nabbrev add : ℕ → ℕ → ℕ\nadd zero m = m\nadd (suc n) m = suc (add n m)\n\
         l : (k : ℕ) → ℕ\nl k = let s : L ℕ = {level} in ?\n\n\
         p : (k : ℕ) (s : L ℕ) → At k s → W k\np k s at = ?\n",
         p : (k : ℕ) → W k\np k = ?\n\nq : (k : ℕ) → H {half} k\nq k = ?\n\n\
         q : (k : ℕ) → ℕ\nq k = let s : L ℕ = {open} in ?\n\n\
         r : (k : ℕ) → ℕ\nr k = let T0 : Type 0 = ℕ in {doubling}let U : Type 0 = T17 × Of {wide} in let u : U → ℕ = λ _. k in ?\n"
         t : (n : ℕ) → dear (suc n) ≡ dear n\nt n = λ i. dear n\n\
         u : (n : ℕ) → Tag (cons (behind n) nil) → Tag (cons (dear n) nil)\nu n x = x\n"
         v : (k : ℕ) (s : L ℕ) → At k s → ℕ\nv k s at = let t : Of {wide} = of in ?\n\n\
        !g.by_shape.as_ref().expect("a display").whole
        !is_whole(&c, "h") && balanced(lines) && lines.len() < room.lines,
        !plain.contains("computed") && plain.contains("no proof of `get 0 (cons a"),
        !top.cut() && top.goal.normal_note.is_none() && !top.felt,
        "    boundary i = 0 ↦ {}\n      | i = 1 ↦ nil\n",
        "    s ≔ {}\n      : L ℕ\n    t ≔ of\n      : {}\n",
        "  ⊢ (s : L ℕ) →
        "(cons zero ".repeat(50),
        "(s : L ℕ) →
        "(s : L ℕ) →
        "(s : L ℕ) →
        "(suc ".repeat(150),
        "(suc ".repeat(17),
        "(suc ".repeat(250),
        "(suc ".repeat(300),
        "(times (suc n) (times (ten (ten (ten (ten zero))))",
        "(times (suc n) (times (ten zero)",
        "(times (suc n) (times (ten zero)",
        "(times hundred (times (ten zero)",
        ")".repeat(150)
        ")".repeat(17)
        ")".repeat(250)
        ")".repeat(300)
        ")".repeat(400)
        ")".repeat(50)
        ".before".repeat(depth - 1)
        "0 < len s  (unfolded: T (ltb 0 (len s)))  (`len s` computes no further: `len` matches on `s`)"
        "[needs a calm machine] the goal took {took:?}; 60 s are allowed"
        "`nil` is not a constructor of `ℕ`",
        "`search`: no proof of `a ≡ c`",
        "a : (s : ℕ) → (p : (ℕ × L ℕ) × ℕ) × len (cons 0 p.0.1) ≡ p.1 → s ≡ 3
        "a : Computes (seq (load zero) (seq (load (suc zero)) (seq (load (suc (suc zero))) (test (suc zero) skip (load zero)))))
        "a : Computes (seq (load zero) (test (suc zero) skip (load zero)))
        "abbrev add : ℕ → ℕ → ℕ
        "abbrev add : ℕ → ℕ → ℕ
        "abbrev after : L (ℕ → ℕ) → ℕ → ℕ
        "abbrev All : (ℕ → Type 0) → L ℕ → Type 0
        "abbrev ap : {A B : Type 0} (f : A → B) {a b : A} → a ≡ b → f a ≡ f b
        "abbrev app : L ℕ → L ℕ → L ℕ
        "abbrev Arrows : ℕ → L ℕ → Type 0
        "abbrev Both : L ℕ → Type 0
        "abbrev Both : L ℕ → Type 0
        "abbrev Chain : ℕ → L ℕ → Type 0
        "abbrev Chain : ℕ → L ℕ → Type 0
        "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\
        "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\
        "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\
        "abbrev Deep : ℕ → L ℕ → Type 0
        "abbrev down : ℕ → ℕ → ℕ
        "abbrev E : L ℕ → Type 0
        "abbrev evenT : ℕ → ℕ → Type 0
        "abbrev far : L ℕ → ℕ
        "abbrev get : ℕ → L ℕ → ℕ
        "abbrev get : ℕ → L ℕ → ℕ
        "abbrev get : ℕ → L ℕ → ℕ
        "abbrev get : ℕ → L ℕ → ℕ
        "abbrev get : ℕ → L ℕ → ℕ
        "abbrev itself : (G : Type 0) → G → G
        "abbrev made : Bool → (ℕ → Type 0) → Type 0
        "abbrev many : ℕ → Cmd
        "abbrev Many : ℕ → ℕ → Type 0
        "abbrev One : L ℕ → Type 0
        "abbrev pick : ℕ → ℕ × ℕ → ℕ
        "abbrev prog : Cmd
        "abbrev rep : ℕ → ℕ → L ℕ
        "abbrev rep : ℕ → ℕ → L ℕ
        "abbrev ten : ℕ → ℕ
        "abbrev W : (ℕ → Type 0) → L ℕ → Type 0
        "abbrev walk : ℕ → L ℕ → L ℕ
        "abbrev wf : ℕ → ℕ
        "abbrev Within : (ℕ × ℕ × ℕ → ℕ) → ℕ → ℕ × ℕ × ℕ → Type 0
        "as much as fits: {wide}"
        "at {BELOW} steps all should fit: cut {}, felt {}, {:?}",
        "at {steps} steps the normal form ran out too"
        "a…b : ℕ
        "c : (s : L ℕ) (i : ℕ) → wp (seq (guard i) (load zero)) s (λ s'. len s' ≡ len s)
        "Computes (seq (guard 0) (load 0))  (computed: (s : L ℕ) → 0 < len s × suc (len s) ≡ len s)"
        "d : (s : L ℕ) → zero < len s
        "data Either (A B : Type 0) : Type 0 where
        "data Holds : L ℕ → Type 0 where
        "data Holds : L ℕ → Type 0 where
        "data Holds : L ℕ → Type 0 where
        "data Kept {{A : Type 0}} (a : A) : Type 0 where
        "data Vec (A : Type 0) : ℕ → Type 0 where
        "e : (a-long-name-for-a-number : ℕ) → record {{ p : {two}; q : {one}; r : {two} }}\ne a-long-name-for-a-number = ?\n"
        "expected type `a ≡ a`, but this has type `b ≡ a`",
        "expected type `b ≡ a`, but this has type `a ≡ a`",
        "f'",
        "g : Computes (test zero {first} (seq (load zero) (load zero)))\ng = ?\n"
        "Holds (cons zero (cons (suc zero) s)) → ".repeat(8),
        "In (ℕ ∷ L ℕ ∷ []) 1 (λ u. u.0) (λ x. x) (i, (l, tt {0}))  (computed: i < len l)"
        "infixr 5 ◌∷◌\ndata R : Type 0 where\n  end : R\n  ◌∷◌ : ℕ → R → R\n\ne : (a b : ℕ) → Id R ({row}end) end\ne a b = ?\n"
        "p'",
        "pub record Over : Type 1 where\n  pub A : Type 0\n  pub B : Type 0\n  pub C : Type 0\n  pub D : Type 0 × (Type 0 × Type 0)\n
        "record Both : Type 0 where
        "record Box (A : Type 0) : Type 0 where
        "record In : Type 0 where
        "record Mag : Type 0 where
        "record P (s : L ℕ) (n : ℕ) : Type 0 where
        "record R : Type 1 where
        "shut : ℕ → ℕ
        "suc (".repeat(400),
        "the bytes no longer end within the call: {last}"
        "the second branch whole, after most of the room: {lines:#?}"
        "this `Prim.refl` lands at index `a` (position 1) but the expected type `Id ℕ a b` has `b` there — long terms are shown computed, as a hole's goal is"
        "v'",
        "w : (s : L ℕ) → suc zero < suc (len s)
        "Z".repeat(200),
        "Z".repeat(200),
        "{:#?}",
        "{:?} of {}",
        "{:?} of {}",
        "{:?} of {}",
        "{:?}",
        "{alone:#?}"
        "{computed:?}"
        "{computed:?}"
        "{computed}"
        "{computed}"
        "{context}"
        "{goal}"
        "{hides}"
        "{last}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:#?}"
        "{lines:?}"
        "{long:#?}"
        "{LONG}u : {{s : L ℕ}} → Tag s → Long s
        "{LONG}u : {{X : Type 0}} → (xs : L X) → Long xs\nu xs = ?\n"
        "{LONG}w : {{s : L ℕ}} → Tag s → (s : L ℕ) → Long s\nw t = ?\n"
        "{MORE}nested : (n : ℕ) → T (even (suc n))
        "{MORE}sealed : (n : ℕ) (s : L ℕ) → len (cons zero s) ≡ dbl (suc n)
        "{MORE}two : (n : ℕ) → T (even (suc (suc n)))
        "{named:#?}"
        "{named}"
        "{nest:#?}"
        "{none:?}"
        "{note}"
        "{over}abbrev T : Bool → Type 0\nT true = Unit {{0}}\nT false = ⊥\n\nshut : ℕ → Bool\nshut n = not (often n true)\n\nt : T (shut 300)\nt = tt\n"
        "{plain}"
        "{plain}"
        "{PRE}abbrev ten : ℕ → ℕ
        "{pre}abbrev W : ℕ → Type 0\nW j = Of {}\n\np : {{k : ℕ}} → Of (cons k nil) → W k\np x = ?\n",
        "{pre}abbrev W : ℕ → Type 0\nW k = Of {0}\n\ndata At (k : ℕ) : L ℕ → Type 0 where\n  at : At k {0}\n\n\
        "{pre}abbrev W : ℕ → Type 0\nW k = Of {wide}\n\nabbrev H : L ℕ → ℕ → Type 0\nH s k = Of {half}\n\n\
        "{pre}p : (k : ℕ) → ℕ\np k = let s : L ℕ = {wide} in let t : Of {wide} = of in let (a, b) : L ℕ × Of {wide} = ({wide}, keep of {wide}) in ?\n\n\
        "{p}"
        "{row}
        "{row}\nabbrev {wide} : L ℕ\n{wide} = nil\n\np : (s : L ℕ) → Pick {wide} (Row s hundred)\np s = ?\n"
        "{row}\np {{ℓ}} : (A : Type ℓ) (s : L ℕ) → Row s hundred\np A s = ?\n"
        "{said}"
        "{short}"
        "{shown:#?}"
        "{shown}"
        "{shown}"
        "{shown}"
        "{shown}"
        "{shown}"
        "{shown}"
        "{shown}"
        "{shown}"
        "{shown}"
        "{shown}"
        "{src}\ne' :\n    {}\ne' = e\n\nl' :\n    {}\nl' = l\n",
        "{src}\nk : (c : {deep}) →\n    {}\nk = h\n",
        "{src}\nn' :\n    {}\nn' = n\n\na' :\n    {}\na' = a\n\nm' :\n    {}\nm' = m\n",
        "{stated}\n{computed}"
        "{text}"
        "{text}"
        "{text}"
        "{THREE}
        "{THREE}
        "{THREE}
        "{TUPLES}abbrev put : (n : ℕ) (K : Ts) → nth n K → Tys K → Tys K
        "{TUPLES}abbrev snd : ℕ × L ℕ → L ℕ
        "{TUPLES}control : (l : L ℕ) (i : ℕ) → i < len (get (suc zero) (ℕ ∷ L ℕ ∷ []) (i , (l , tt)))
        "{TUPLES}within : ℕ → L ℕ → Type 0
        "{t}"
        "{under}"
        "{under}"
        "{u}"
        "{u}"
        "{v}"
        "{w:#?}\n{}",
        "{wide}"
        "{wide}"
        "{wide}"
        "{written_out}"
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}\ndata Tag (s : L ℕ) : Type 0 where\n  tag : Tag s\n\nu : {{s : L ℕ}} → Tag s → Wide s\nu t = ?\n",
        "{}\ne' :\n    {}\ne' = e\n",
        "{}\nh' : Type 0\nh' =\n    {}\n",
        "{}\np' : (s : L ℕ) →\n    {}\np' = p\n\np'' : (s : L ℕ) → {normal}\np'' = p\n",
        "{}\np' :\n    {}\np' = p\n",
        "{}\nq : Pick {} (Computes (seq (load zero) (test (suc zero) skip (load zero))))\nq = ?\n",
        &[
        &[
        &[
        &[
        &[
        &entry("h").ty.as_ref().expect("a type").glued,
        &holes,
        &holes,
        &holes,
        &lines[mark..]
        &two.goal.as_ref().expect("a goal").glued,
        &wide_stated.goal.as_ref().expect("a goal").glued,
        (
        (
        (
        (
        (
        (
        (
        (   Unit {0}
        ("applied", one),
        ("beyond", two),
        ("bound", "c.n"),
        ("computed", "c.inner.a d.n"),
        ("d", None),
        ("field", "f table ≡ 0"),
        ("first-of-two", one),
        ("grown", "f (onto 64 nil) ≡ 0"),
        ("hidden", "c.n"),
        ("hidden", "f (cons (rep 64 7) nil) ≡ 0"),
        ("kept", &[false, true, true][..]),
        ("label", "c.n"),
        ("left", "`Path ℕ b (f b)` is none"),
        ("left-out", listed),
        ("longer", "no proof of `a ≡ b`"),
        ("matched", one),
        ("Mine (Pre h.A h.B h.C) g.A g.B", "Mine (Pre ‹h..›) g.A g.B"),
        ("Mine g.A g.B g.C", "Mine g.A g.B g.C"),
        ("missing", listed),
        ("named", listed),
        ("named", two),
        ("none", ""),
        ("Num none none z", "Num none none 0"),
        ("numbered", listed),
        ("On (none, none) (more none) none", "On ‹..›"),
        ("part", "is `.1`, `a ≡ b`"),
        ("part", "no proof of `a ≡ a × a ≡ b`"),
        ("part-repeats", "is `.1`, `a ≡ b`"),
        ("pattern", listed),
        ("Pre g.A g.D.0 g.D.1.0", "Pre ‹g..›"),
        ("Pre g.A h.B g.C", "Pre g.A h.B g.C"),
        ("Pre h.A h.D.0 K", "Pre h.A h.D.0 K"),
        ("premise", "its premise `a ≡ b`"),
        ("projected", one),
        ("repeats", "no proof of `a ≡ b`"),
        ("row", "f (rep 64 0) ≡ 0"),
        ("short", "f (zeros 64) ≡ 64"),
        ("stated", "c.inner c.inner.a"),
        ("Step g.A g.B g.C ⊥ g", "Step ‹g..› ⊥ g"),
        ("Step K K K ⊥ g", "Step ‹..› ⊥ g"),
        ("stray", listed),
        ("taken", "`lem (get 0 (cons a"),
        ("too-long", two),
        ("tuple", one),
        ("tuple", written),
        ("Two g.A g.B", "Two g.A g.B"),
        ("unfolded", "c.inner.l c.inner.a"),
        ("unnamed", "its premise `f a ≡ b`"),
        ("unnamed", "was searched reads `f a ≡ b`"),
        ("waited", &[false, true]),
        (&*blank.decided_by[0].slot_type.glued, blank.note.is_some())
        (0, vec!["t".to_string()])
        (0..items).rev().fold("nil".to_string(), |tail, n| {
        (0..items).rev().fold("nil".to_string(), |tail, n| {
        (0..lines.len())
        (0..n)
        (computed.expect("a computed form"), took)
        (crate::report::goal_type_text(&self.goal), normal)
        (lines.iter())
        (out_of_scope("z").len(), out_of_scope("y")),
        (step, "Step ‹g..› h"),
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        ))
        )),
        ));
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
        ..Default::default()
        ..Default::default()
        .as_deref()
        .as_ref()
        .by_shape
        .collect();
        .collect();
        .collect();
        .computed
        .expect("a clause has fired");
        .expect("eight rows fit");
        .expect("no step limit cuts the computed form short");
        .filter(|l| l.trim_start().starts_with('×'))
        .find(|(_, seen)| seen.cut())
        .first()
        .goals
        .is_some_and(|laid| laid.whole)
        .iter()
        .iter()
        .last()
        .lines
        .map(|e| e.words().into_owned())
        .map(|k| (k * 1_000, run_once(&src, k * 1_000, true)))
        .map(|l| l.len() - l.trim_start().len())
        .map(|n| format!("let T{n} : Type 0 = T{0} × T{0} in ", n - 1))
        .map(|n| rows(&(8 * n).to_string()))
        .position(|l| *l == "  × ( T (not (ltb 0 (len s))) →"))
        .rev()
        .rposition(|l| l.trim_start().starts_with("× …")))
        .take_while(|src| !run_once(src, BELOW, false).felt)
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
        .unwrap_or_else(|| panic!("{name} has no goal: {:?}", d.errors));
        .unwrap_or_else(|| panic!("{name} is on one line: {}", goal(c, name)))
        // (as `antt check` prints them: four columns in)
        // (not a later call of `onto`, which holds the list so far)
        0 < len s
        0 < len s
        0 => "s".to_string(),
        1,
        1,
        3,
        [
        [
        ["name", "shown", "field", "unnamed", "named"].map(computed),
        ["on", "plain", "ref", "Shut", "Loc"].contains(&name.trim_start_matches("lib.App."))
        ["projected", "picked", "whole"].map(computed),
        ["type", "term", "short", "long"].map(computed),
        [None, Some("Box (P r.a)"), None, None, Some("Box (P n)")]
        [Some("g.pre n k"), Some("g.pre n n"), None]
        [Some("p.0 < k"), Some("p.0 < k"), None, None]
        ]
        ]
        ],
        ],
        ],
        ],
        ],
        ];
        _ => format!("(three s {0} {0})", tree(deep - 1)),
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!goal(&c, name).contains("paste back"));
        assert!(!goal(&c, name).contains("paste back"), "{name}");
        assert!(!text(name).contains("≔ …"), "{}", text(name));
        assert!(decl(&pasted, "t").errors.is_empty(), "{stated}");
        assert!(decl(&pasted, "t").errors.is_empty(), "{stated}");
        assert!(g.by_shape.is_none() && g.computed.is_some(), "{deep}");
        assert!(goal(&c, "q").len() > 4_000, "{}", goal(&c, "q").len());
        assert!(goal.by_shape.is_none(), "{fuel}");
        assert!(goal.contains(&format!("⊢ {folded}\n")), "{goal}");
        assert!(is_whole(&c, "p") && by_shape(&c, "p").len() > 1);
        assert!(is_whole(&c, name) && balanced(lines), "{name}: {lines:#?}");
        assert!(lines.len() > 5 && balanced(lines), "{lines:#?}");
        assert!(refusal.contains(&format!("`{folded}`")), "{refusal}");
        assert!(said("a").contains(shown), "{}", said("a"));
        assert!(said.contains(stated), "{name}: {said}");
        assert!(said.starts_with(first) && !said.contains(LINE), "{said}");
        assert!(shown.contains("tcoe 0 1 (k. E a b) p"), "{shown}");
        assert!(shown.contains("tcoe 0 1 (k. E ℕ) p"), "{shown}");
        assert!(shown.iter().all(|l| l.len() <= width), "{name}: {shown:#?}");
        assert!(so.eq(computed.iter().copied()), "{said:#?}");
        assert!(text.lines().all(|line| line.len() <= 190), "{text}");
        assert!(took > 0);
        assert_eq!(
        assert_eq!(
        assert_eq!(computed(name).as_deref(), Some(shown), "{name}");
        assert_eq!(d.status, admitted, "{name}': {:?}", d.errors);
        assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
        assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
        assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
        assert_eq!(decl(&c, name).goals[0].computed, None, "{name}");
        assert_eq!(goal(&check(&text), "t"), stated);
        assert_eq!(goal.computed.is_some(), computed, "{fuel}");
        assert_eq!(goal.contains("does not paste back"), folded.contains('‹'));
        assert_eq!(listed(name, 0).as_deref(), Some(shown), "{name}");
        assert_eq!(note, said, "{name}");
        assert_eq!(squeezed(&lines.join(" ")), squeezed(stated));
        at_column(2, "× ( T (not (ltb 0 (len s))) →"),
        by_shape(&c, "a").join("\n    "),
        by_shape(&c, "e").len()
        by_shape(&c, "e").len()
        by_shape(&c, "e").len()
        by_shape(&c, "h").join("\n"),
        by_shape(&c, "m").join("\n    ")
        by_shape(&c, "n").join("\n    "),
        calls,
        check(&format!(
        check_with(
        check_with(app, "lib.App", &mut below, CheckOptions::on(stack))
        code = format!("(seq (load zero) {code})");
        code = format!("(test zero {code} {code})");
        code = format!("(test zero {code} {code})");
        computed("a").as_deref(),
        computed("b").as_deref(),
        computed("bare"),
        computed("beyond"),
        computed("made"),
        computed("through"),
        computed("with_a_binder"),
        computed(0).as_deref(),
        computed,
        computed.is_some_and(|it| it.starts_with("With (λ x. 1 ≡ x) × ")
        computed.is_some_and(|text| !text.contains('\n')),
        computed.is_some_and(|t| t.contains("…[not reached]"))
        computed.starts_with("(s : L ℕ) → 0 < len s × (Unit {0} × "),
        computed.starts_with("Unit {0} × (Unit {0} × ("),
        context.contains("(computed: P (cons a (cons d s)) 0)"),
        context[1].value_lines.as_ref().expect("filled"),
        context[2].ty_lines.as_ref().expect("filled"),
        crate::report::goal_text(&decl(&c, "a").goals[0]),
        crate::report::goal_type_text(g).contains(crate::report::AN_ITEM_IN_A_MARK)
        decl(&c, "n").goals[0].computed.as_deref(),
        decl(&c, "p").goals[0].stated_lines.is_none()
        decl(&c, "u").goals[0].computed.as_deref(),
        decl(&c, "u").goals[0].computed.as_deref(),
        decl(&c, "u").goals[0].computed.is_none() && is_whole(&c, "u"),
        decl(&c, "v").goals[0].computed.as_deref(),
        decl(&c, "w").goals[0]
        elsewhere: None,
        elsewhere: None,
        entry("h").ty_lines.as_ref().expect("filled"),
        face.join("\n      ")
        first = format!("(seq (load zero) {first})");
        first.starts_with("(x : ") && first.contains('…') && first.len() > 60,
        for k in 1..=depth {
        for x in wide {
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
        format!("  q : {one};"),
        format!("  r : {two}}}"),
        format!("f' : (k : ℕ) → Of {wide} → Of (\n    {pasted})\nf' k x = x\n"),
        format!("H {half} k\n    (unfolded: Of {half})")
        format!("len (cons 0 s) ≡ len s  (computed: suc (len s) ≡ len s)  {waits}")
        format!("ltb 1 (suc (len s)) ≡ true  (computed: ltb 0 (len s) ≡ true)  {waits}")
        format!("p' : (k : ℕ) → Of {wide} →\n    {pasted}\np' k x = x\n"),
        format!("record {{p : {two};"),
        format!("v' : (k : ℕ) → Of {wide} → Of (\n    {pasted})\nv' k x = x\n"),
        format!("{:?}", c.decls.last().expect("t").notes)
        format!("{item}{}{then}", levels.concat())
        format!("{row}\np : (s : L ℕ) → Pick {list} (Row s hundred)\np s = ?\n")
        g.computed
        g.computed.as_ref().expect("computed"),
        g.computed.is_none() && stated.len() > 400,
        g.stated_lines.as_ref().expect("filled"),
        goal(&c, "a"),
        goal(&c, "a"),
        goal(&c, "b"),
        goal(&c, "b"),
        goal(&c, "c"),
        goal(&c, "d"),
        goal(&c, "e"),
        goal(&c, "f"),
        goal(&c, "h")
        goal(&c, "h"),
        goal(&c, "h").starts_with(&lines.join("\n    ")),
        goal(&c, "p"),
        goal(&c, "p"),
        goal(&c, "q"),
        goal(&c, "r"),
        goal(&c, "u")
        goal(&c, "u").ends_with(
        goal(&c, "w")
        goal.contains("By ‹g..› d") && !goal.contains("g.B"),
        goal_type_text_in(g, 4, &room)
        has("× (T (ltb x (suc (len s))) ⊎ T (ltb (x' x) (suc (len s))))"),
        hides.contains("in the goal `get 0 (cons (pick a b)") && !hides.contains("as printed"),
        holes,
        holes,
        in_room(both - 1),
        is_whole(&c, "e") && balanced(lines) && !lines.iter().any(|l| l.contains('…')),
        is_whole(&c, "e") && balanced(lines) && !lines.iter().any(|l| l.contains('…')),
        is_whole(&c, "k") && (2..=4).contains(&nest.len()),
        is_whole(&c, "q") && (2..=8).contains(&alone.len()) && alone[0].starts_with("Holds (cons"),
        laid.out_of_scope.clone()
        last.starts_with("    (computed from: Pick (") && last.contains('…') && last.len() < 200,
        last.starts_with("× R x 0") && last.len() < whole.len(),
        len s ≡ len s )"
        let (goal, refusal) = shown(ty, Some(folds));
        let (item, levels) = call.item();
        let (stated, _) = shown.split_once("  (").unwrap_or((&shown, ""));
        let (stated, _) = shown.split_once("  (").unwrap_or((&shown, ""));
        let (stated, lines) = (
        let admitted = crate::session::Status::Admitted;
        let all = decl(&c, name).goals[hole].projections.as_ref()?;
        let blank = &decl(&c, name).obligations[0];
        let c = check(&format!(
        let c = check(&format!("{f}g : (n : ℕ) → At (f {fuel} n)\ng n = ?\n"));
        let c = check(&format!("{pre}{src}"));
        let c = check(&src(items));
        let c = check_with(&src, "lib.App", modules, options);
        let c = crate::session::check_file(&src, stack);
        let c = match plain {
        let computed = computed.unwrap_or_else(|| panic!("{name} has no computed form"));
        let computed = decl(&c, "p").goals[0].computed.clone();
        let computed = decl(&c, name).goals[0].computed.as_deref();
        let computed = self.goal.computed.as_deref();
        let d = decl(&c, &format!("{name}'"));
        let d = decl(&c, name);
        let d = decl(&c, name);
        let d = decl(&c, name);
        let d = decl(&c, name);
        let d = decl(&pasted, name);
        let each = all
        let fault = Fault {
        let files = [
        let first = "computed as a goal is, one side reads `a ≡ a` (expected); computed as a goal is, one side reads `b ≡ a` (found); ";
        let g = &decl(&c, "p").goals[0];
        let g = &decl(&c, "q").goals[0];
        let g = &decl(&c, name).goals[0];
        let goal = &decl(&c, "g").goals[0];
        let item = item.map_or("Type", |it| it.trim_start_matches("lib.App."));
        let laid = decl(&c, name).goals[0].by_shape.as_ref().expect("laid out");
        let lines = by_shape(&c, name);
        let lines = by_shape(&c, name);
        let lines = by_shape(c, "e");
        let list = list(n);
        let modules = &mut MemoryModules(Default::default());
        let modules = &mut MemoryModules(Default::default());
        let mut below = MemoryModules(
        let mut lets = "let a0 : T0 = (n , n) in ".to_string();
        let mut types = "abbrev T0 : Type 0\nT0 = ℕ × ℕ\n\n".to_string();
        let normal = self.goal.goal.as_ref().and_then(|g| g.normal.clone());
        let note = decl(&c, name).goals[0].normal_note.as_deref();
        let note = note.map(|it| it.trim_start_matches(crate::report::READS_THE_SAME));
        let on = CheckOptions::on(stack);
        let options = CheckOptions {
        let options = CheckOptions {
        let options = CheckOptions {
        let pasted = check(&text(&format!("let it : {stated} = ? in it")));
        let pasted = check(&text(&format!("let it : {stated} = ? in it")));
        let r = decl(&c, "r");
        let record = c.group_records.iter().find(|g| g.name == "r");
        let room = TextRoom {
        let row = |&(of, place): &(&str, _)| crate::session::WantedArgument {
        let said = decl(&c, name).errors[0].words();
        let said = decl(&c, name).errors[0].words();
        let said = said(name);
        let said = said(name);
        let said: Vec<_> = decl(&c, name).errors.iter().map(|e| e.words()).collect();
        let shown = crate::report::context_lines(g);
        let shown = goal(&c, "p");
        let shown = goal(&check(&text("?")), "t");
        let shown = goal(&check(&text("?")), "t");
        let so = (said.iter()).map(|it| it.contains("`b ≡ a`") && !it.contains("searched"));
        let squeezed = |text: &str| text.split_whitespace().collect::<String>();
        let src = format!("{over}{text}");
        let step = |it: &Then| match it {
        let text = format!(
        let text = text(name, &c);
        let text = |body: &str| {
        let text = |body: &str| {
        let then: String = call.then.iter().map(step).collect();
        let took = crate::session::COMPUTED_FORMS_TOOK.get();
        let wanted = wanted.iter().map(row).collect();
        let width = crate::report::BY_SHAPE.width;
        lines
        lines
        lines.iter().any(|l| l.contains("a…b")) && is_whole(&c, "k"),
        lines.iter().any(|l| l.contains("× …")) && lines.iter().any(|l| l.contains("ℕ →")),
        lines.iter().any(|l| l.trim_start().starts_with(").")),
        lines.iter().filter(|l| l.ends_with('→')).count(),
        lines.join("\n    ")
        lines.join("\n    ")
        lines.join("\n    ")
        lines.join("\n    ")
        lines.join("\n    ")
        lines.join("\n    "),
        lines.last().map(|l| l.trim_start()),
        lines.last().map(|l| l.trim_start()),
        lines.len() < 60 && lines.iter().all(|l| l.len() <= room.width),
        lines.len() <= crate::report::BY_SHAPE.lines && balanced(lines),
        lines.len() <= room.lines && lines.len() + 4 > room.lines,
        lines.len() <= room.lines && lines.len() > room.lines / 2,
        lines.len() > 1 && is_whole(&c, "q") && balanced(lines),
        lines.len() > 1 && lines.iter().all(|l| l.len() <= room.width),
        lines.len() > 20 && balanced(lines) && !is_whole(&c, "f"),
        lines[0].ends_with("), for `pred (?1 x y)` to be `pred x`"),
        lines[1..151].iter().all(|l| l == "0 < len s →"),
        list(100)
        list(16),
        list(40)
        list(400)
        list(57),
        list(64),
        list(64),
        list(64),
        list(64),
        list(64),
        long(600)
        long(600).replace('k', "zero")
        long.iter().any(|l| l.trim_start().starts_with(")))")),
        long.join("\n    ")
        many(420),
        mark + 1 < lines.len()
        mark.is_some_and(|mark| lines[mark].trim_start().starts_with("× …")),
        marked(&c) == [1] && !is_whole(&c, "e"),
        marked(&c),
        marked(&c),
        marked(&c),
        marked(&c).is_empty() && is_whole(&c, "e") && by_shape(&c, "e").len() < 100,
        marked(&c).is_empty() && is_whole(&c, "e"),
        marks(&lines[..second]) >= 3 && marks(&lines[second..]) >= 3,
        named.starts_with("(x : L (L (0 < len (app s (")
        none.iter().all(|it| ["-", "- | -"].contains(&&**it)),
        note.starts_with("computing it took more than 200000 steps"),
        p.contains("    s ≔ … : L ℕ\n    t ≔ of\n      : Of "),
        pasted += &format!(
        pasted += &format!(
        plain.contains("(get 0 (cons a") && !plain.contains(LINE),
        read("(both n).1"),
        read("elim n as (λ _. ℕ) [ zero ↦ zero | suc k ↦ k ]"),
        read("p.0"),
        said("by-cc")
        said("by-cc").contains("was searched reads `a ≡ b`"),
        said("by-rw")
        said("by-rw").contains("Looked for `suc a` in the goal `a ≡ b`"),
        said("by_where")
        said("by_where").contains("in the goal `get a (cons a nil) ≡ b`"),
        said("long")
        said("long").contains("no proof of `a ≡ b`")
        said("none")
        said("none").contains("is built with `record {}`, not as a tuple"),
        said("shows-it")
        said("shows-it").contains("\ncomputed, the type that was searched reads `a ≡ b`"),
        said("t"),
        said("unnamed")
        said("unnamed").contains("`p` is not in scope here"),
        said.contains("`suc (dear n)`") && !said.contains("200000 steps"),
        second > 200 && second + 4 == lines.len(),
        Seen {
        seen.goal.normal_note, None,
        short.contains("a value of `Both (cons a nil)`")
        shown
        shown
        shown.contains(" (…))")
        shown.contains("→ …") && shown.contains("so a form that holds it does not paste back"),
        shown.contains(&format!(
        shown.contains(&lines.join("\n    ")) && !shown.contains("[cut"),
        shown.normal.as_deref(),
        shown.starts_with("Row s hundred  (computed: Asked s true × (")
        shown.starts_with(&format!("{computed}\n    (computed from: {stated})"))
        shown.starts_with(&format!("{on_one_line}\n    (computed from: ")),
        shown.starts_with(by_shape(&c, "w")[0].as_str())
        small
        Some("(elim n as (λ x. ℕ) [ zero ↦ 0 | suc k ↦ k ]) ≡ 0")
        Some("(s : L ℕ) → T (ltb 0 (len s)) × Path ℕ (suc (len s)) (len s)")
        Some("Behind n × Dom f × Unit {0}")
        Some("f (cons 1 (rep 70 0)) ≡ f (cons 1 (cons 1 xs))")
        Some("f (rep 64 0) (cons 0 (cons 0 nil)) ≡ 64")
        Some("P (elim n as (λ x. ℕ) [ zero ↦ 0 | suc k ↦ k ])")
        Some("record {low : Small n; shut : closed n; any : X; within : L X}")
        Some("record {s as s' : ℕ; so : P s s'}")
        Some("runs b prog × Unit {0}")
        Some("Unit {0} × Both × ⊥ × when (ltb n 1) (Nothing n)")
        Some("when b (First (pair (suc (len s)) m))")
        Some("when b (Held (plus k (suc (len s))))")
        Some("when b (Keep {A = T0} (n, n) (suc (len s)))")
        Some("when b (Through (suc (len s), m))")
        Some("× len s ≡ len s )")
        Some("× len s ≡ len s")
        Some(each.collect::<Vec<_>>().join(" "))
        src(1),
        src(100),
        src(30),
        src(450)
        src(450),
        src(70),
        stated.len() + computed.len() > room.width,
        stated.len() > 600 && lines.len() > 3 && lines.iter().all(|l| l.len() <= room.width),
        t.starts_with("expected type `a ≡ ?0 a b h`, but this has type `b ≡ a × ℕ`")
        text("h")
        text("h").contains("x ≔ … : L ℕ × L ℕ  (not in scope)"),
        text.contains("\n    (computed from: Computes (many (times (ten 0) ")
        text.split_whitespace()
        text.starts_with("(s : L ℕ) →\n        0 < len s\n      × ( Unit {0}\n"),
        told(&[("Seq", FromTheEnd(0))]),
        took.as_secs() < 60,
        top.cut(),
        top.felt,
        top.goal.normal_note
        tree(5)
        tree(5),
        two.computed.as_ref().expect("computed"),
        ty.join("\n      ")
        u.contains("the expected type `P a b` has `b` there") && !u.contains("get"),
        u.starts_with("as printed, the two types differ only where one has `a` (expected)")
        under.contains("\n    (unfolded:\n      Holds (cons 0 ") && !under.contains("computed"),
        v.starts_with("expected type `Q {1} a`, but this has type `Q {0} a` — "),
        value.join("\n    "),
        w.out_of_scope.is_empty() && w.pastes_back(),
        whole: crate::report::GOAL_CAP,
        whole: crate::report::GOAL_CAP,
        whole: normal.len() - 1,
        whole: on_one_line.len(),
        wide.len()
        wide.len() <= crate::report::BY_SHAPE.width,
        wide.len() > crate::report::BY_SHAPE.width - 16,
        wide.lines()
        wide.starts_with("ℕ | W (ℕ = ℕ)") && wide.ends_with("(_ = ℕ)"),
        wide.trim_start().starts_with("0 < len (app s (app s (") && wide.contains("(…)"),
        wide_stated.computed.as_ref().expect("computed"),
        written_out.starts_with("f (cons (cons 0 (cons 0 ") && !written_out.contains("go"),
        |n: usize| ["a-long-name-for-a-number ≡ a-long-name-for-a-number"; 2][..n].join(" → ");
        }
        }
        }
        })
        })
        })
        })
        })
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
        × len s ≡ len s )
      1 < len s →
      1 < len s →
      2 < len s →
      × ( ( T (ltb 0 (len s)) →
      × ( ( Unit {0} →
      × ( 1 < suc (len s)
      × ( 2 < suc (suc (len s))
      × ( 2 < suc (suc (len s))
      × ( 3 < suc (suc (len s))
      × ( T (not (ltb 0 (len s))) →
      × ( Unit {0}
      × ( Unit {0}
      × ( ⊥ →
      × suc (suc (len s)) ≡ suc (suc (len s)) ))))
    &(laid.by_shape.as_ref())
    ( 0 < len s →
    (c.decls.iter().find(|d| d.name == name))
    (computed from: (s : L ℕ) → Flat (cons 0 (cons 0 s)) × Nest (cons 0 (cons 0 s)))"
    (computed from: Computes (seq (load 0) (seq (load 1) (seq (load 2) (test 1 skip (load 0))))))
    (computed from: Computes (seq (load 0) (test 1 skip (load 0))))"
    (what follows {whole} leaves nothing out)"
    )
    )
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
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
    .expect("a mark");
    .expect("the second");
    // (165 bytes with what stands before it: too long for the goal's one line, and not too wide for a line of the display)
    // (420 hypotheses take more lines by their shape than the room has: filled they take few)
    // (700 parts of some 110 bytes, by a long name: more than is printed of a goal's form)
    // (`another` differs from `longer`, so the goal `longer` has no `let`; `repeats` and `part-repeats`, whose large parts are the same, are searched with a `let` for each)
    // (`by_wide` may be too large with `w` written out)
    // (a call in what the definition stands for comes to the argument, or to a part of it: what fires from there on is the argument's)
    // (a chain of arrows by its shape: a line for the binder, one for each of the eight hypotheses, one for the conclusion)
    // (a clause of `ltb` has fired, and the recursive call that it left is shown as that call)
    // (a function through `Below`, which has no call by cases to stop at)
    // (a goal that has no shape is filled likewise, where it stood on one line)
    // (a host tells one piece of advice once, so the line is no part of it)
    // (a hypothesis for each number, so that by its shape the display has more lines than its room)
    // (a long stated type costs no more than under a display)
    // (A nest ends in as many closing brackets as it is deep. Where they are more than a line holds, a line is broken among them.)
    // (a note that quotes the refusal goes by its plain reading)
    // (a part with a name keeps the name)
    // (a projection that a definition's body makes has fired, under the one that stands on the call)
    // (a stated type that fits its line stands there as it did)
    // (also in a comparison that waits)
    // (an abstract definition does not unfold here, and what its body makes is not asked)
    // (an eliminator still waits)
    // (and in the type of a blank that stays open)
    // (as `antt check` prints them: four columns in)
    // (as many projections wait after the firing as before it)
    // (between them stand the first branch's closing brackets, on lines of their own)
    // (each component takes some thousands of steps: those that the steps reach are shown, and the rest is said not to be reached)
    // (for both still, filled: by their shapes there is room for the conclusion alone)
    // (for one: the hypothesis, which is the second line, stays cut)
    // (in a host's room too small for the lines, the form on one line stands in their place)
    // (in a room that does not hold the normal form nothing that is shown has the label)
    // (It is laid out by shape, though the form is longer than what is printed of it. That there is no normal form is not said
    // (it would be many times as long)
    // (marks in the first branch and in the second)
    // (more hypotheses than the display has lines)
    // (no text here can name `go`)
    // (not where the stated type names what the text cannot: there the normal form may be the one that pastes back)
    // (nothing more fires among the arguments of `◌≡◌`, so `Last` stays)
    // (of a longer one the text has the beginning, and a host's larger room all: its lines would push the next goals away)
    // (one that fits a line is not filled)
    // (one that is too long to be shown whole is cut short, as under any display)
    // (one with a word that is wider than a line cannot be filled, and stands on one line)
    // (over one line's room: laid out by shape)
    // (six bytes more for each line but the first, and the stated type cut short)
    // (six columns a level, and at the last only four)
    // (so also where the stated type is wider than a line, which is then filled over lines: the cut under a display would take most of it)
    // (so is what fires beyond the argument's first firing)
    // (so it does where `rw` found no occurrence, unless either form shows the endpoint or a call hides it)
    // (so long that the whole text does not fit the room filled either)
    // (so long that the whole text does not fit the room filled either)
    // (so too in a trial run)
    // (Such a form is short, and yet not whole: a display that leaves something out does not give way to it.)
    // (the argument is a call that makes the tuple)
    // (the brackets that do not fit behind the mark stand on lines of their own)
    // (the call makes a tuple, so the projection has fired, though the component is again a `.1` of a variable)
    // (the clause would fire only under a further name among the next call's arguments)
    // (the conclusion is too long for all the room: then the hypothesis has it)
    // (The control: the clause fires in what the argument's definition makes, and `makes s` stays under the name. So it does not fire there.)
    // (the control: the same call of `twice` fires in what `Fits` stands for)
    // (the control: the same two definitions, of types)
    // (The display's marks are told of by name. One in a form under it is told of too.)
    // (the lines hold no more bytes than the one line: two blanks before the conclusion, and no blank behind an arrow)
    // (the normal form is still in the report)
    // (the normal form takes more steps than a display has, and until now nothing was shown of such a goal)
    // (the primer's example)
    // (the report on one line is as it was)
    // (the same text, but for where its lines end: one may end between two closing brackets)
    // (The shorter list would fit by its shape, an item to a line and each further in. It is filled with the longer, which would not.)
    // (the stated type stands whole under it, not cut short as under a display: nothing that stood on the one line is left out)
    // (the steps run out under the λ: the rest is shown as if it had not been tried)
    // (the text does not come to the second part)
    // (the tuple has a line, since it is too large to be written out in the lines of its parts)
    // (the two lists take few lines, none far in)
    // (the two together take no more than one text may: the normal form is left out first)
    // (the words of the one line, on far fewer lines than there are hypotheses, none too wide)
    // (there is room for both)
    // (this says why, if there is no goal or no display)
    // (too long to be shown whole: the display, with what it leaves out marked)
    // (too many lines for the room; and longer than all that is printed to be laid out)
    // (two refusals at one place, and a comparison that waited and is told first)
    // (under a binder that the comparison does not stand under, a name may mean another variable)
    // (under a display by shape it is cut short, as before)
    // (what a cut text shows whole reads as usual)
    // (what an `unfolding` line could open is still looked for as where there is no normal form)
    // (what the line shows and cannot be written at the hole is said under it, once)
    // (where no proof was found, the computed form stands in the quote's place)
    // (where the clause names it, nothing is said)
    // (where the projection has fired and the chain goes on to a call, that call is judged as any other: a stuck one stays, and so does one that only stands for
    // A nest that would fit by its shape, each item further in, and would be mostly blanks so, is filled.
    // A word that is wider than a line cannot be helped: the display leaves something out, and the whole type stands in for it on one line, as before.
    // nothing computes in the first two: the display is the stated type's own, and no line under it says what it was computed from
    // something)
    // Two forms that each fit a line, and do not fit one together, have a line each: the computed form first.
    // under a computed form that is shown; the record keeps it.)
    // Under a display of the stated type stands its normal form, as it stood behind the type on one line.
    /// All that the goal shows: its text, and the normal form, which the text leaves out beside a computed form that is whole.
    /// it came from a record
    /// its group met a limit of this run's, and gets no record
    /// The computed form stops short.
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
    admitted(
    admitted(
    admitted(
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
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
    assert!(!advice.contains("shown computed"), "{advice}");
    assert!(!cold.felt, "the first run made no record of `r`");
    assert!(!cold.reused, "the cache was not empty");
    assert!(!crate::report::goal_text_in(g, &larger).contains("…[cut"));
    assert!(!crate::report::goal_text_in(last("p"), &larger).contains('…'));
    assert!(!goal(&c, "e").contains("paste back"));
    assert!(!goal(&c, "k").contains("paste back"));
    assert!(!goal(&c, "u").contains("paste back"), "{}", goal(&c, "u"));
    assert!(!goal(&c, "v").contains("paste back"), "{}", goal(&c, "v"));
    assert!(!is_whole(&c, "b") && balanced(lines), "{lines:#?}");
    assert!(!is_whole(&c, "e") && line.len() > crate::report::WHOLE_IN_TEXT);
    assert!(!is_whole(&c, "e"));
    assert!(!is_whole(&c, "w") && !wide.contains('…'), "{wide}");
    assert!(!said("a").contains("not in scope"), "{}", said("a"));
    assert!(!shown.contains("not shown"), "{shown}");
    assert!(!shown.contains('ℓ'), "{shown}");
    assert!(!text("p", &unnamed).contains("…[cut"));
    assert!(!told(&marked));
    assert!(!u.lines.iter().any(|l| l.contains('X')), "{u:#?}");
    assert!((4..=16).contains(&of_the_lists.len()), "{lines:#?}");
    assert!(alone.iter().all(|l| l.len() <= room.width), "{alone:#?}");
    assert!(balanced(by_shape(&c, "m")), "{:#?}", by_shape(&c, "m"));
    assert!(balanced(lines) && !is_whole(&c, "b"), "{lines:#?}");
    assert!(balanced(lines) && !is_whole(&c, "f"), "{lines:#?}");
    assert!(balanced(lines), "{lines:#?}");
    assert!(balanced(lines), "{lines:#?}");
    assert!(beside.ends_with("suc (len s) ≡ 0"), "{beside}");
    assert!(by_shape(&c, "e").len() > 20);
    assert!(by_shape(&c, "m").len() < 120, "{}", by_shape(&c, "m").len());
    assert!(by_shape(&c, "q").len() > 2 && decl(&c, "q").goals[0].stated_lines.is_none());
    assert!(bytes <= on_one_line.len(), "{bytes}");
    assert!(bytes <= room.bytes && bytes > room.bytes / 2, "{bytes}");
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(closed.contains("Path Bool true false"), "{closed}");
    assert!(cold.cut(), "shown whole: {:?}", cold.goal.computed);
    assert!(computed.contains(" × …[not reached])"), "{computed}");
    assert!(computed.contains(antt_text::show::NOT_REACHED) && !is_whole(&c, "p"));
    assert!(computed.contains(antt_text::show::NOT_REACHED) && computed.len() < 1_000);
    assert!(computed.len() > crate::report::WHOLE_IN_TEXT, "{computed}");
    assert!(context("a").ends_with(&format!("{line}\nt : All P xs")));
    assert!(context("b").ends_with(line), "{}", context("b"));
    assert!(cut.lines().all(|line| line.len() <= 190), "{cut}");
    assert!(decl(&c, "r").goals[0].by_shape.is_none());
    assert!(display.len() + 5 < both);
    assert!(entry("k").ty_lines.is_none() && entry("o").ty_lines.is_none());
    assert!(g.normal_note.is_some(), "the normal form fits its steps");
    assert!(g.unfolded_lines.is_none() && g.context[1].value_lines.is_none());
    assert!(goal(&c, "e").starts_with(lines[0].as_str()) && !goal(&c, "e").contains("paste back"));
    assert!(goal.contains(step) && refusal.contains(step), "{goal}");
    assert!(has("(x : ℕ)") && has("× (x' : ℕ → ℕ)"), "{named:#?}");
    assert!(is_whole(&c, "e") && balanced(lines), "{lines:#?}");
    assert!(is_whole(&c, "e") && line.len() < crate::report::WHOLE_IN_TEXT);
    assert!(is_whole(&c, "h") && balanced(lines), "{lines:#?}");
    assert!(is_whole(&c, "h") && lines.len() == 152, "{lines:#?}");
    assert!(is_whole(&c, "h"));
    assert!(is_whole(&c, "h"));
    assert!(is_whole(&c, "h"), "{lines:#?}");
    assert!(is_whole(&c, "l") && balanced(long), "{long:#?}");
    assert!(is_whole(&c, "u") && !shown.contains('…'), "{shown}");
    assert!(is_whole(&c, "w") && stated.len() > 3_000);
    assert!(is_whole(&c, "z") && lines.len() > 1, "{lines:#?}");
    assert!(laid(&c, "v").pastes_back(), "{:#?}", laid(&c, "v"));
    assert!(last.bytes().all(|b| b == b')'), "{last}");
    assert!(last.ends_with(" …"), "{last}");
    assert!(lines.iter().all(|l| l.len() <= room.width), "{lines:#?}");
    assert!(lines.iter().all(|l| l.len() <= room.width), "{lines:#?}");
    assert!(lines.iter().all(|l| l.len() <= room.width), "{lines:#?}");
    assert!(lines.iter().all(|l| l.len() <= room.width), "{lines:#?}");
    assert!(lines.iter().all(|l| l.len() <= room.width), "{lines:#?}");
    assert!(lines.iter().all(|l| l.len() <= room.width), "{lines:#?}");
    assert!(lines.iter().all(|l| l.len() <= room.width), "{lines:#?}");
    assert!(lines.iter().all(|l| margin(l) <= 16), "{lines:#?}");
    assert!(lines.len() < 9 && is_whole(&c, "e"), "{lines:#?}");
    assert!(lines.len() > 3 && lines.len() <= room.lines, "{lines:#?}");
    assert!(lines[0].ends_with("that compares them)"), "{lines:?}");
    assert!(lines[0].ends_with("to be `pred m`"), "{lines:?}");
    assert!(lines[0].starts_with("0 <"), "{lines:#?}");
    assert!(long.iter().all(|l| l.len() <= room.width), "{long:#?}");
    assert!(notes.contains("`⊥` (expected)"), "{notes}");
    assert!(open.contains("took more than 200000 steps"), "{open}");
    assert!(p.contains("    a ≔ … : L ℕ\n    b ≔ …\n      : Of "), "{p}");
    assert!(r.lines.iter().any(|l| l.contains("(r n)")), "{r:#?}");
    assert!(r.pastes_back(), "{r:#?}");
    assert!(said("b").contains("x.0"), "{}", said("b"));
    assert!(said("late").contains(late), "{}", said("late"));
    assert!(said("plain").ends_with("has type `ℕ`"));
    assert!(said.contains("reads `p.0 < k`"), "{said}");
    assert!(said.len() == 4 && as_told, "{said:#?}");
    assert!(seen.felt, "cut short at {steps} steps, and recorded");
    assert!(short.ends_with(told), "{short}");
    assert!(shown.normal.is_some());
    assert!(stated.len() > 400 && lines.len() > 2, "{lines:#?}");
    assert!(text("f", &c).contains(&shown), "{}", text("f", &c));
    assert!(text("r").contains("k : U → ℕ"), "{}", text("r"));
    assert!(text("v", &c).contains(&shown), "{}", text("v", &c));
    assert!(told(&marked));
    assert!(told.contains("unfolding hid"), "{told}");
    assert!(took < 50_000, "{took}");
    assert!(took < 800_000, "{took}");
    assert!(two.by_shape.is_none() && stated.len() <= room.width && computed.len() <= room.width);
    assert!(u.pastes_back(), "{u:#?}");
    assert!(u.whole && !u.pastes_back(), "{u:#?}");
    assert!(warm.reused, "the second run elaborated `r` again");
    assert!(wide_stated.by_shape.is_none() && stated.len() > room.width);
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!((instance.fields.len(), instance.paths.len()), (0, 2));
    assert_eq!(["makes", "literal", "reach"].map(computed), [None; 3]);
    assert_eq!([&many[0], &many[9]], [&format!("ℕ | {REFERENCE}"); 2]);
    assert_eq!(at_column(4, "( T (ltb 0 (len s)) →"), 1, "{lines:#?}");
    assert_eq!(by_shape(&c, "a").len(), 10, "{:#?}", by_shape(&c, "a"));
    assert_eq!(by_shape(&c, "e"), lines);
    assert_eq!(cold.goal.normal_note, None);
    assert_eq!(columns[..3], [2, 8, 14], "{columns:?}");
    assert_eq!(columns[columns.len() - 2..], [92, 96], "{columns:?}");
    assert_eq!(computed("a_parameter"), Some("ℕ"));
    assert_eq!(computed("a_whole_type"), Some("(L ℕ → ℕ) → ℕ"));
    assert_eq!(computed("abstract"), None);
    assert_eq!(computed("again"), Some("i < len p.1"));
    assert_eq!(computed("an_operator"), Some("n ≡ n"));
    assert_eq!(computed("applied"), None);
    assert_eq!(computed("applied"), Some("Unit {0} × Q s"));
    assert_eq!(computed("argument"), Some("Fits w 2"));
    assert_eq!(computed("at_another"), Some("join j s s ⊨ 0 → ℕ"));
    assert_eq!(computed("b"), Some("i < len p.1"));
    assert_eq!(computed("bare"), Some("suc (len s) ≡ x"));
    assert_eq!(computed("begins"), Some("P (s ∗ t) (size s)"));
    assert_eq!(computed("below"), None);
    assert_eq!(computed("body"), Some("n ≡ 4"));
    assert_eq!(computed("both"), Some("when b (suc (len s) ≡ suc (len s))"));
    assert_eq!(computed("by-cases"), Some("when b (cases (suc (len s)))"));
    assert_eq!(computed("by_cases"), Some("P (cons k s) 0"));
    assert_eq!(computed("coercion"), Some("P (carry A a) × Unit {0}"));
    assert_eq!(computed("control"), Some("i < len l"));
    assert_eq!(computed("down"), Some("within i l"));
    assert_eq!(computed("e"), Some("made b (λ n. suc (len s) ≡ n)"));
    assert_eq!(computed("elsewhere").as_deref(), Some("K (inr x)"));
    assert_eq!(computed("fires"), Some("s ∗ s ⊨ suc (len s) → ℕ"));
    assert_eq!(computed("further"), None);
    assert_eq!(computed("further"), Some("n < n"));
    assert_eq!(computed("gives_way"), Some("P (cons a (cons d s)) 0"));
    assert_eq!(computed("goes-in"), Some("i < len q.1"));
    assert_eq!(computed("goes-on"), Some("T (ltb i 2)"));
    assert_eq!(computed("held"), Some("when b (Held (suc (len s)))"));
    assert_eq!(computed("here").as_deref(), Some("K e"));
    assert_eq!(computed("in_a_field"), Some("record {it : P s (size s)}"));
    assert_eq!(computed("itself"), None);
    assert_eq!(computed("kept"), None);
    assert_eq!(computed("left"), Some("(both n).1 ≡ 0"));
    assert_eq!(computed("left"), Some("suc (len s) ≡ dbl n"));
    assert_eq!(computed("long"), None);
    assert_eq!(computed("longer"), Some("len t < suc (len s)"));
    assert_eq!(computed("made"), Some("i < len q.1"));
    assert_eq!(computed("mid"), Some("i < (same q).0"));
    assert_eq!(computed("middle"), Some("when b (Last (suc (len s)) s)"));
    assert_eq!(computed("named"), Some("i < len (snd p)"));
    assert_eq!(computed("neither"), None);
    assert_eq!(computed("nested"), None);
    assert_eq!(computed("none"), Some("p.0 ≡ 0"));
    assert_eq!(computed("outside"), Some("P (join k s s) 0"));
    assert_eq!(computed("over_it"), Some("twice s ⊨ suc (len s) → ℕ"));
    assert_eq!(computed("over_it_outside"), None);
    assert_eq!(computed("own"), Some("when b (Same (suc (len s)) (len s))"));
    assert_eq!(computed("p"), Some("(stands m).mul a b ≡ suc (len s)"));
    assert_eq!(computed("p"), Some("made b (λ n. ⊥ × n ≡ n)"));
    assert_eq!(computed("pair"), Some("x ≡ y"));
    assert_eq!(computed("part"), Some("when b (First (suc (len s), m))"));
    assert_eq!(computed("path"), None);
    assert_eq!(computed("product"), None);
    assert_eq!(computed("projected"), None);
    assert_eq!(computed("projected"), None);
    assert_eq!(computed("q"), Some("suc (m.mul b a) ≡ 0"));
    assert_eq!(computed("sealed"), Some("suc (len s) ≡ suc (suc (dbl n))"));
    assert_eq!(computed("second"), Some("when b (suc (len s) ≡ 0)"));
    assert_eq!(computed("stands-for"), Some("x < y"));
    assert_eq!(computed("stays"), None);
    assert_eq!(computed("stuck"), None);
    assert_eq!(computed("stuck"), None);
    assert_eq!(computed("t"), Some("P (c.1.0 c.0)"));
    assert_eq!(computed("term"), None);
    assert_eq!(computed("tuple"), None);
    assert_eq!(computed("twice"), Some("i < len c.args.d.1.1"));
    assert_eq!(computed("type"), Some("Same n (suc (len s))"));
    assert_eq!(computed("u"), None);
    assert_eq!(computed("unfolds"), Some("when b (suc (len s) ≡ 0)"));
    assert_eq!(computed("variable"), Some("p.1 ≡ 0"));
    assert_eq!(computed("w"), None);
    assert_eq!(computed("with_no_block"), None);
    assert_eq!(computed("within"), Some("when b (suc (len s) ≡ 0)"));
    assert_eq!(computed("written"), Some("T (ltb 0 (len s))"));
    assert_eq!(computed(12), None);
    assert_eq!(computed, "L (k ≡ k)");
    assert_eq!(computed, "T (even n)");
    assert_eq!(computed, Some("0 ≡ len s"));
    assert_eq!(computed, Some("P (fa v)"));
    assert_eq!(computed.matches("k ≡ k").count(), 100, "{computed}");
    assert_eq!(cut.matches("…[cut: the first 150 of ").count(), 2, "{cut}");
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
    assert_eq!(decl(&c, "d").goals[0].computed, None);
    assert_eq!(decl(&c, "e").goals[0].computed, None);
    assert_eq!(decl(&c, "g").goals[0].computed.as_deref(), Some("p.0 ≡ 1"));
    assert_eq!(decl(&c, "k").goals[0].computed, None);
    assert_eq!(decl(&c, "p").goals[0].computed, None);
    assert_eq!(decl(&c, "p").goals[0].stated_lines, None);
    assert_eq!(entry("u").ty_lines.as_ref(), Some(lines));
    assert_eq!(fields, ["L (Told n n n n)", "n < n"]);
    assert_eq!(format!("({})", kept.glued), wide);
    assert_eq!(g.computed.as_deref(), Some("n ≡ 1"));
    assert_eq!(goal(&c, "e"), "0 < len (cons 0 s)  (computed: Unit {0})");
    assert_eq!(goal(&c, "p"), "G  (computed: L Bool × L Bool)");
    assert_eq!(goal(&c, "p"), under);
    assert_eq!(goal(&c, "p").lines().count(), 1, "{}", goal(&c, "p"));
    assert_eq!(in_room(both), goal(&c, "p"));
    assert_eq!(laid(&c, "r").out_of_scope, ["r'"]);
    assert_eq!(lines.len(), 1, "{lines:#?}");
    assert_eq!(lines.len(), 3, "{lines:#?}");
    assert_eq!(lines[0], "(s : L ℕ) →");
    assert_eq!(lines[151], "  len s ≡ len s");
    assert_eq!(lines[1].trim_start(), "0 < len s");
    assert_eq!(lines[2].trim_start(), "× len s ≡ len s");
    assert_eq!(listed("waits", 1), None);
    assert_eq!(marked(&c), [by_shape(&c, "e").len() - 1]);
    assert_eq!(normal.matches("Is (far s)").count(), 160, "{normal:.200}");
    assert_eq!(open("blank"), ("a ≡ c", false));
    assert_eq!(open("hidden"), ("x.0 ≡ c", true));
    assert_eq!(shown.len(), 2 + 2 * lines.len(), "{shown:#?}");
    assert_eq!(shown[1], format!("h : {}", lines[0]), "{shown:#?}");
    assert_eq!(squeezed(&lines.join(" ")), squeezed(stated));
    assert_eq!(squeezed(&lines.join(" ")), squeezed(stated));
    assert_eq!(squeezed(&lines.join(" ")), squeezed(stated));
    assert_eq!(squeezed(&lines.join(" ")), squeezed(stated));
    assert_eq!(squeezed(&unfolded), squeezed(normal));
    assert_eq!(stated("as_it_stands"), "P (late s) 0");
    assert_eq!(stay.map(computed), [None; 5]);
    assert_eq!(told(&[]), [""; 5]);
    assert_eq!(told(&deeper)[3], "lib.App.seq 1 at `done`: load 1 | -");
    assert_eq!(u.out_of_scope, ["s"]);
    assert_eq!(warm.shown(), cold.shown());
    assert_eq!(words(&lines.join(" ")), words(line));
    assert_eq!(words, plain_words);
    Cache, CheckOptions, Checked, DeclReport, Fault, FaultAt, MemoryModules, check_with,
    check_with_fault,
    cold
    computed_forms_read_back(
    computed_forms_read_back(
    computed_forms_read_back(
    computed_forms_read_back(
    computed_forms_read_back(
    computed_forms_read_back(&holes, &[("a", "(l : L ℕ) (i : ℕ)", "l i")]);
    computed_forms_read_back(holes, &[("longer", "(s t : L ℕ)", "s t")]);
    computed_forms_read_back(holes, &[("type", "(n : ℕ) (s : L ℕ)", "n s")]);
    const LINE: &str = " — both types are shown computed, as a hole's goal is";
    const REFERENCE: &str = "on (sig.result = ref (plain nat)) .Ty";
    const REST: &str = "lib.App.Seq 1 at `done`: rest code | cons (load 1) (cons (guard 2) nil)";
    const TYPES: &str = "record Row : Type 1 where
    const WALK: &str = "record Seq (n : ℕ) (c : L Cmd) : Type 0 where
    count('(') == count(')') && count('{') == count('}') && count('[') == count(']')
    crate::report::goal_type_text(&decl(c, name).goals[0])
    decl(c, name).goals[0]
    decl(c, name).goals[0].by_shape.clone().expect("laid out")
    dir
    felt: bool,
    fn cut(&self) -> bool {
    fn said(call: &Call) -> String {
    fn shown(&self) -> (String, Option<String>) {
    for (fuel, computed) in [(2, true), (24, false), (40, false)] {
    for (name, ..) in names {
    for (name, binders, variables) in names {
    for (name, computed) in [
    for (name, computed) in [
    for (name, computed) in [
    for (name, fields) in [
    for (name, said) in [
    for (name, shown) in [
    for (name, shown) in [
    for (name, stated) in [
    for (name, wide) in [("later", &["P", "h"][..]), ("twice", &["h"][..])] {
    for (ty, folded) in [
    for _ in 0..10 {
    for _ in 0..1_200 {
    for _ in 0..1_200 {
    for _ in 0..9 {
    for deep in [11, 14] {
    for definition in ["ℕ → Type 0 = E a b", "ℕ → ℕ → Type 0 = E a"] {
    for indices in ["{X : Type 0} → L X", "⦃u : Unit {0}⦄ → L ⊥"] {
    for items in [30, 1] {
    for name in ["a", "d", "n"] {
    for name in ["a'", "d'", "n'"] {
    for name in ["e'", "l'"] {
    for name in ["n", "a", "m"] {
    for name in ["n", "a"] {
    for name in ["n'", "a'", "m'"] {
    for name in ["p", "q", "v", "f"] {
    for name in ["p'", "p''"] {
    for name in ["q", "l", "r"] {
    for name in ["short", "stuck", "by_wide"] {
    for rest in ["[ j = 0 ∨ j = 1 ] → ℕ", "(([ j = 0 ∨ j = 1 ] → ℕ) [ ])"] {
    for said in [said("w"), said("x")] {
    for shown in ["(cons 0 xs) ≡ n`", "`Path ℕ (suc (len xs)) n`"] {
    format!(
    format!(
    go (suc k) = cons n (go k)
    go : ℕ → L ℕ
    go : ℕ → L ℕ
    go k = rep 64 k
    go zero = nil
    goal: crate::report::Goal,
    laid.in_marks.push("‹private lib.M.f›".into());
    let (arrows, zeros) = ("ℕ → ".repeat(30), " zero".repeat(30));
    let (computed, lines) = (
    let (computed, took) = computed_and_its_steps(
    let (computed, took) = computed_and_its_steps(
    let (depth, room) = (40, crate::report::BY_SHAPE);
    let (display, lines) = (by_shape(&c, "p"), g.stated_lines.as_ref().expect("filled"));
    let (goal, _) = shown("(d : Dec g.A) → Of g.A g.B g.C d", Some(folds));
    let (goal, refusal) = shown(step, None);
    let (lines, room) = (by_shape(&c, "e"), crate::report::BY_SHAPE);
    let (lines, room) = (by_shape(&c, "e"), crate::report::BY_SHAPE);
    let (lines, room) = (by_shape(&c, "e"), crate::report::BY_SHAPE);
    let (lines, room) = (by_shape(&c, "h"), crate::report::BY_SHAPE);
    let (lines, room) = (by_shape(&c, "h"), crate::report::BY_SHAPE);
    let (lines, room) = (by_shape(&c, "h"), crate::report::BY_SHAPE);
    let (lines, room) = (by_shape(&c, "q"), crate::report::BY_SHAPE);
    let (lines, room) = (by_shape(&c, "z"), crate::report::BY_SHAPE);
    let (long, longer) = (table(14), table(300));
    let (one, two) = ("`a < suc a`", "`a ≡ a × (a ≡ a × a < suc a)`");
    let (one, two) = (fact(1), fact(2));
    let (plain_words, none) = told(None);
    let (src, dir) = (src.to_string(), dir.to_path_buf());
    let (stated, computed) = (
    let (stated, computed) = (
    let (stated, lines) = (
    let (stated, normal) = (&t.glued, t.normal.as_ref().expect("a normal form"));
    let (steps, seen) = (1..BELOW / 1_000)
    let (value, ty) = (
    let (wide, half) = (long(40), long(16));
    let (wide, open, level) = (long("nil"), long("?"), long("(lv k)"));
    let (wide, s) = (vec!["(zero < len s)"; 700].join(" × "), "s".repeat(100));
    let (words, mut calls) = told(Some(|name| {
    let _ = by_shape(c, name);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let admitted = |src: String, name: &str| {
    let advice = crate::message::antt_syntax::parts(advice.expect("advice"));
    let advice = decl(&c, "long").errors[0].message.advice();
    let alone = by_shape(&c, "q");
    let another = longer.replace("nil", "(cons b nil)");
    let app = "from lib.Made use N, R, P, Box, Name, Shown, Field, Index, On, made, Literal, Reach
    let as_told = said.iter().zip(parts).all(|(it, so)| it.contains(so));
    let at = |text: &str| lines.iter().position(|l| l.contains(text));
    let at_column = |n: usize, text: &str| {
    let began = std::time::Instant::now();
    let beside = computed("beside").expect("computed");
    let big = format!("{}(suc zero){}", "(dbl ".repeat(17), ")".repeat(17));
    let both = stated.len() + normal.len();
    let bytes: usize = lines.iter().map(String::len).sum();
    let bytes: usize = lines.iter().map(|l| l.len() + 5).sum();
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
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!("f : Computes {code}\nf = ?\n"));
    let c = check(&format!("f : Computes {code}\nf = ?\n"));
    let c = check(&format!("h : Computes {code}\nh = ?\n"));
    let c = check(&format!("{}\nw : (s : L ℕ) → {stated}\nw = ?\n", src(1)));
    let c = check(&holes);
    let c = check(&holes);
    let c = check(&holes);
    let c = check(&holes);
    let c = check(&pasted);
    let c = check(&pasted);
    let c = check(&pasted);
    let c = check(&pasted);
    let c = check(&pasted);
    let c = check(&pasted);
    let c = check(&pasted);
    let c = check(&pasted);
    let c = check(&src(100));
    let c = check(&src(13));
    let c = check(&src(2_500));
    let c = check(&src(2_500));
    let c = check(&src(30));
    let c = check(&src(450));
    let c = check(&src(5));
    let c = check(&src(5));
    let c = check(&src(70));
    let c = check(&src);
    let c = check(&src);
    let c = check(&src);
    let c = check(&src);
    let c = check(&src);
    let c = check(&src);
    let c = check(&src);
    let c = check(&text("λ k. ?"));
    let c = check(&text("λ r. ?"));
    let c = check(holes);
    let c = check(holes);
    let c = check(holes);
    let c = check(holes);
    let c = check(holes);
    let c = check(holes);
    let c = two(10, 10);
    let c = two(8, 8);
    let c = two(9, 11);
    let c = two(9, 9);
    let call = CALLS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let closed = said("t : P (often 300 true) false\nt = refl\n");
    let cold = recorded_and_shown_alike(&rows(thousand), "in-part");
    let cold = recorded_and_shown_alike(&src, "plain");
    let cold = run_over(src, &dir, None, false);
    let columns: Vec<usize> = (by_shape(&c, "h").iter())
    let computed = "`record {low : a ≡ a; high : a < suc a}`";
    let computed = decl(&c, "b").goals[0].computed.as_deref();
    let computed = decl(&c, "g").goals[0].computed.as_deref();
    let computed = decl(&c, "g").goals[0].computed.as_deref();
    let computed = decl(&c, "is").goals[0].computed.as_deref();
    let computed = decl(&c, "p").goals[0].computed.as_deref();
    let computed = decl(&c, "two").goals[0]
    let computed = g.computed.as_deref().expect("shown in part");
    let computed = g.computed.as_deref().expect("shown in part");
    let computed = g.computed.as_deref().expect("shown in part");
    let computed = g.computed.as_ref().expect("computed");
    let computed = |depth| decl(&check(&text(depth)), "far").goals[0].computed.clone();
    let computed = |name: &str| decl(&c, name).goals[0].computed.clone();
    let computed = |name: &str| decl(&c, name).goals[0].computed.clone();
    let computed = |name: &str| decl(&c, name).goals[1].computed.clone();
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    let computed = |name| decl(&c, name).goals[0].computed.as_deref();
    let context = &decl(&c, "v").goals[0].context;
    let context = decl(&c, "gives_way").goals[0].context_text();
    let context = |name| decl(&c, name).goals[0].context_text();
    let count = |c: char| lines.iter().map(|l| l.matches(c).count()).sum::<usize>();
    let cut = text("p", &longer);
    let d = decl(&c, "e'");
    let d = decl(&c, "e'");
    let d = decl(&c, "e'");
    let d = decl(&c, "h'");
    let d = decl(&c, "h'");
    let d = decl(&c, "h'");
    let d = decl(&c, "k");
    let d = decl(&c, "p'");
    let d = decl(c, name);
    let deep = format!("Deep {}zero{}", "(suc ".repeat(depth), ")".repeat(depth));
    let deeper = [("Seq", 1), ("cons", 0), ("seq", 1)].map(|(of, k)| (of, FromTheStart(k)));
    let depth = 40;
    let dir = scratch(&format!("{steps}-{plain}"));
    let dir = scratch(tag);
    let dir = std::env::temp_dir().join(name);
    let display = display.join("\n    ");
    let doubling: String = (1..=17)
    let entry = |name: &str| (g.context.iter().find(|e| e.name == name)).expect("a line");
    let f = "abbrev pick : Bool → ℕ → ℕ → ℕ\npick true a b = a\npick false a b = b\n\n\
    let face = (decl(&c, "f").goals[0].boundary[0].lines.as_ref()).expect("filled");
    let fact =
    let far = "suc (".repeat(1500) + "zero" + &")".repeat(1500);
    let fields = decl(&c, "fields").goals[0].records[0].fields.iter();
    let fields: Vec<&str> = fields.map(|field| &*field.ty.glued).collect();
    let first = lines[0].trim_start();
    let folds: fn(&str) -> bool = |name| name.starts_with("lib.Made.") || name == "g";
    let g = &decl(&c, "e").goals[0];
    let g = &decl(&c, "g").goals[0];
    let g = &decl(&c, "l").goals[0];
    let g = &decl(&c, "p").goals[0];
    let g = &decl(&c, "p").goals[0];
    let g = &decl(&c, "p").goals[0];
    let g = &decl(&c, "r").goals[0];
    let g = &decl(&c, "r'").goals[0];
    let g = &decl(&c, "w").goals[0];
    let g = &decl(&c, "z").goals[0];
    let g = &decl(&longer, "p").goals[0];
    let has = |text: &str| named.iter().any(|l| l.trim_start() == text);
    let hides = said("a-call-hides-it");
    let holes = "a : Computes (seq (load zero) (seq (load (suc zero)) (seq (load (suc (suc zero))) (test (suc zero) skip (load zero)))))
    let holes = "abbrev One : ℕ → L ℕ → Type 0
    let holes = "abbrev Same : ℕ → ℕ → Type 0
    let holes = "abbrev same : ℕ → ℕ → ℕ
    let holes = "abbrev Twice : (ℕ → ℕ) → ℕ → Type 0
    let holes = format!(
    let holes = format!(
    let holes = format!(
    let holes = format!(
    let in_room = |whole: usize| {
    let instance = &decl(&c, "of_an_instance").goals[0].records[0];
    let kept = last("p").context[1].value.as_ref().expect("a value");
    let laid = d
    let laid = marked.by_shape.as_mut().expect("a display");
    let larger = crate::report::TextRoom {
    let larger = crate::report::TextRoom {
    let last = goal(&c, "q");
    let last = last.lines().last().expect("a line");
    let last = lines.last().expect("a line").trim();
    let last = lines.last().expect("lines");
    let last = |name: &str| decl(&c, name).goals.last().expect("a goal");
    let last = |whole: &str| {
    let late = "body is `pred m`, but the extension (path) type requires `pred k`";
    let line = "h : All P (cons x xs)  (computed: P x × All P xs)";
    let line = decl(&c, "e").goals[0].computed.as_ref().expect("computed");
    let line = decl(&c, "w").goals[0].computed.as_ref().expect("computed");
    let line = g.computed.as_ref().expect("computed");
    let lines = (decl(&c, "p").goals[0].unfolded_lines.as_ref()).expect("filled");
    let lines = [
    let lines = by_shape(&c, "b");
    let lines = by_shape(&c, "b");
    let lines = by_shape(&c, "e");
    let lines = by_shape(&c, "e");
    let lines = by_shape(&c, "e");
    let lines = by_shape(&c, "f");
    let lines = by_shape(&c, "f");
    let lines = by_shape(&c, "g");
    let lines = by_shape(&c, "h");
    let lines = by_shape(&c, "h");
    let lines = by_shape(&c, "k");
    let lines = crate::report::blanks_that_wait(&decl(&c, "g").goals[0]);
    let lines = crate::report::blanks_that_wait(&decl(&c, "under").goals[0]);
    let lines = crate::report::blanks_that_wait(&decl(&c, "waits").goals[0]);
    let lines = wide_stated.stated_lines.as_ref().expect("filled");
    let list = format!("{}nil{}", "(cons zero ".repeat(50), ")".repeat(50));
    let list = format!("{}nil{}", "cons zero (".repeat(70), ")".repeat(70));
    let list = |items: usize| {
    let list = |items: usize| {
    let list = |n: usize| format!("{}nil{}", "(cons zero ".repeat(n), ")".repeat(n));
    let list = |n: usize| format!("{}nil{}", "(cons zero ".repeat(n), ")".repeat(n));
    let list = |n: usize| format!("{}nil{}", "(cons zero ".repeat(n), ")".repeat(n));
    let listed = " — its fields are `low`, `high`";
    let listed = |name, hole: usize| {
    let long = by_shape(&c, "l");
    let long = |end: &str| format!("{}{end}{}", "(cons k ".repeat(40), ")".repeat(40));
    let long = |n: usize| format!("{}nil{}", "(cons k ".repeat(n), ")".repeat(n));
    let longer = check(&format!(
    let made =
    let made = "mod Inner
    let many = calls.split_off(calls.len() - 10);
    let many = |n: usize| {
    let margin = |l: &String| l.len() - l.trim_start().len();
    let mark = (lines
    let mark = (lines[..second].iter()).rposition(|l| !l.bytes().all(|b| b == b')'));
    let marked = |c: &Checked| -> Vec<usize> {
    let marks = |lines: &[String]| lines.iter().filter(|l| l.contains('…')).count();
    let mut code = "(load zero)".to_string();
    let mut code = "(load zero)".to_string();
    let mut code = "skip".to_string();
    let mut first = "skip".to_string();
    let mut marked = g.clone();
    let mut pasted = holes.to_string();
    let mut pasted = holes.to_string();
    let name = format!("antt-computed-{tag}-{}-{call}", std::process::id());
    let named = by_shape(&c, "m")[1].trim_start();
    let named = by_shape(&c, "n");
    let nest = (0..2_400).fold("s".to_string(), |inner, _| format!("(app s {inner})"));
    let nest = by_shape(&c, "k");
    let nine = "(suc (suc (suc b))) ".repeat(9);
    let normal = (g.goal.as_ref().and_then(|t| t.normal.as_ref())).expect("a normal form");
    let normal = shown.normal.as_deref().expect("a normal form");
    let note = g.normal_note.as_deref().expect("no normal form");
    let notes = antt_terms::with_large_stack(move |stack| {
    let of_the_lists: Vec<&String> = lines.iter().filter(|l| l.contains("cons")).collect();
    let on_one_line = decl(&c, "h").goals[0].computed.as_ref().expect("computed");
    let open = said("t : (b : Bool) → P (often 300 true) b\nt b = refl\n");
    let open = |name| {
    let out_of_scope = |name: &str| {
    let over = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Bool : Type 0 where\n  true false : Bool\n\nabbrev not : Bool → Bool\nnot true = false\nnot false = true\n\nabbrev flips : ℕ → Bool → Bool\nflips zero b = b\nflips (suc n) b = not (flips n b)\n\nabbrev often : ℕ → Bool → Bool\noften zero b = b\noften (suc n) b = flips 300 (often n b)\n\nabbrev P : Bool → Bool → Type 0\nP a b = (i : 𝕀) → Bool [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev refl : {a : Bool} → P a a\nrefl {a = a} = λ i. a\n\n";
    let own = "pub Mine : (A B C : Type 0) → Type 0\nMine A B C = A\n";
    let p = text("p");
    let parts = [
    let pasted = check(&format!(
    let pasted = face.join("\n    ");
    let pasted = format!(
    let pasted = format!(
    let pasted = format!("{src}\ne' :\n    {}\ne' = e\n", lines.join("\n    "));
    let pasted = format!("{src}\ne' :\n    {}\ne' = e\n", lines.join("\n    "));
    let pasted = format!("{src}\nh' :\n    {}\nh' = h\n", lines.join("\n    "));
    let pasted = format!("{src}\nh' :\n    {}\nh' = h\n", lines.join("\n    "));
    let pasted = lines.join("\n    ");
    let pasted = value.join("\n    ");
    let plain = decl(&c, "long").errors[0].plain_words();
    let plain = decl(&c, "u").errors[0].plain_words();
    let pre = "data Of (s : L ℕ) : Type 0 where\n  of : Of s\n\n";
    let pre = "data Of (s : L ℕ) : Type 0 where\n  of : Of s\n\nkeep : {A : Type 0} → A → L ℕ → A\nkeep a s = a\n\nlv {ℓ} : ℕ → L ℕ\nlv k = nil\n\n";
    let r = laid(&c, "r");
    let read = |last: &str| {
    let room = crate::report::BY_SHAPE;
    let room = crate::report::BY_SHAPE;
    let room = crate::report::BY_SHAPE;
    let room = crate::report::TextRoom {
    let room = crate::report::UNDER_A_COMPUTED_FORM;
    let rounds = format!("{}(suc zero){}", "(dbl ".repeat(16), ")".repeat(16));
    let rounds = format!("{}(suc zero){}", "(dbl ".repeat(22), ")".repeat(22));
    let row = "a ∷ b ∷ ".repeat(40);
    let row = a_row_that_is_not_reached("Boxed (record { ℓ : ℕ })").replace(
    let row = a_row_that_is_not_reached("Boxed (record { ℓ : ℕ })").replace(
    let row = a_row_that_is_not_reached("Boxed ℕ");
    let row = a_row_that_is_not_reached("zero < len s");
    let rows = |n: usize| "(zero < len s) → ".repeat(n);
    let s = "s".repeat(60);
    let said = decl(&c, "refused").errors[0].words();
    let said = decl(&c, "t").errors[0].words().into_owned();
    let said = |name: &str| decl(&c, name).errors[0].words().into_owned();
    let said = |name: &str| decl(&c, name).errors[0].words().into_owned();
    let said = |name: &str| decl(&c, name).errors[0].words().into_owned();
    let said = |name| decl(&c, name).errors[0].words().into_owned();
    let said = |name| decl(&c, name).errors[0].words().into_owned();
    let said = |name| decl(&c, name).errors[0].words().into_owned();
    let said = |text: &str| {
    let said: Vec<_> = (decl(&c, "t").errors.iter())
    let second = (lines
    let second = at("T (not (ltb 0 (len s))) →").unwrap_or_else(|| panic!("{lines:#?}"));
    let seen = run_over(src, &dir, Some(steps), plain);
    let short = said("short");
    let short = said("short");
    let shown = crate::report::context_lines(g);
    let shown = crate::report::goal_type_text_in(&decl(&c, "h").goals[0], 4, &small);
    let shown = crate::report::goal_type_text_in(g, 4, &room);
    let shown = decl(&c, "b").goals[0].goal.as_ref().expect("a type");
    let shown = decl(&c, "p").goals[0].goal.as_ref().expect("a type");
    let shown = decl(&c, "p").goals[0].goal.as_ref().expect("a type");
    let shown = format!(
    let shown = format!(
    let shown = goal(&c, "e");
    let shown = goal(&c, "g");
    let shown = goal(&c, "h");
    let shown = goal(&c, "p");
    let shown = goal(&c, "p");
    let shown = goal(&c, "p");
    let shown = goal(&c, "p");
    let shown = goal(&c, "t");
    let shown = goal(&c, "u");
    let shown = goal(&c, "w");
    let shown = |ty: &'static str, folds: Option<fn(&str) -> bool>| {
    let small = crate::report::TextRoom {
    let small = format!("(three s {} (three s {} {}))", tree(3), tree(2), tree(1));
    let squeezed = |text: &str| text.split_whitespace().collect::<String>();
    let squeezed = |text: &str| text.split_whitespace().collect::<String>();
    let squeezed = |text: &str| text.split_whitespace().collect::<String>();
    let squeezed = |text: &str| text.split_whitespace().collect::<String>();
    let squeezed = |text: &str| text.split_whitespace().collect::<String>();
    let src = (1..16)
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!("{PRE}{row}\nr : (s : L ℕ) → Row s 6\nr = ?h\n");
    let src = format!("{PRE}{text}");
    let src = format!("{PRE}{}{text}", a_row_that_is_not_reached("⊥"));
    let src = |items: usize| {
    let src = |n: usize| {
    let src = |n: usize| {
    let src = |n: usize| {
    let src = |n: usize| {
    let stated = "G ([ i = 0 ↦ [ j = 0 ↦ a | j = 1 ↦ b ] ])";
    let stated = &g.goal.as_ref().expect("a type").glued;
    let stated = &g.goal.as_ref().expect("a type").glued;
    let stated = format!("{}T (not false)", rows(450));
    let stated = |name| &decl(&c, name).goals[0].goal.as_ref().expect("a goal").glued;
    let stated_in_lines = format!("(computed from:\n      {})", lines.join("\n      "));
    let stay = ["implicit", "numeral", "cases", "printed", "passed"];
    let step = "Step g.A g.B g.C (Pre g.A g.B g.C) h";
    let t = g.goal.as_ref().expect("a type");
    let t = said("t");
    let t = tree(5);
    let table = "(cons a (cons b (cons a (cons b (cons a (cons b (cons a (cons b (cons a (cons b nil))))))))))";
    let table = "(ℕ ∷ ℕ ∷ Bool ∷ ℕ ∷ [])";
    let table = format!("{}nil{}", "(cons a ".repeat(24), ")".repeat(24));
    let table = format!("{}nil{}", "(cons a ".repeat(24), ")".repeat(24));
    let table = format!("{}nil{}", "(cons a (cons b ".repeat(30), "))".repeat(30));
    let table = format!("{}nil{}", "(cons a (cons b ".repeat(30), "))".repeat(30));
    let table = format!("{}nil{}", "(cons a (cons b ".repeat(30), "))".repeat(30));
    let table = |n: usize| format!("{}nil{}", "(cons a (cons b ".repeat(n), "))".repeat(n));
    let text = crate::report::goal_type_text(g);
    let text = crate::report::goal_type_text(g);
    let text = |body: &str| {
    let text = |depth: usize| {
    let text = |name: &str, c: &Checked| crate::report::goal_text(&decl(c, name).goals[0]);
    let text = |name: &str| crate::report::goal_text(last(name));
    let thousand = "times (ten zero) (times (ten zero) (ten zero))";
    let told = "has type `One (cons a nil)` — computed, `One (cons a nil)` reads `a < suc a`";
    let told = format!("{:?}", decl(&c, "u").notes);
    let told = |g: &crate::report::Goal| {
    let told = |heads: Option<fn(&str) -> bool>| {
    let told = |wanted: &[(&str, ArgumentPlace)]| {
    let took = began.elapsed();
    let top = run_once(&src, BELOW, true);
    let two = &decl(&c, "t").goals[0];
    let two = |hypothesis: usize, conclusion: usize| {
    let u = laid(&c, "u");
    let u = laid(&c, "u");
    let u = said("u");
    let u = said("u");
    let under = format!("W k\n    (unfolded:\n      {})", lines.join("\n      "));
    let under = goal(&c, "u");
    let unfolded = g.unfolded_lines.as_ref().expect("filled").join("\n      ");
    let unnamed = check(&format!(
    let v = said("v");
    let w = laid(&c, "w");
    let waits = "(`len s` computes no further: `len` matches on `s`)";
    let warm = run_over(src, &dir, None, false);
    let whole = format!("× R x{}", " 0".repeat(30));
    let wide = "w".repeat(200);
    let wide = &lines[1];
    let wide = calls.pop().expect("a refusal");
    let wide = goal(&c, "w");
    let wide = vec!["Q (suc (len s))"; 3445].join(" × ");
    let wide_stated = &decl(&c, "r").goals[0];
    let words = |text: &str| {
    let written = "is built with `record { low = …; high = … }`, not as a tuple";
    let written_out = computed("c").expect("computed");
    marked.goal.as_mut().expect("a type").normal = Some("‹private lib.M.g› 0".into());
    marked.unfolded_lines = None;
    match deep {
    plus' (suc j) k = suc (plus' j k)
    plus' : ℕ → ℕ → ℕ
    plus' zero k = k
    reused: bool,
    seen
    static CALLS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    use antt_text::wire::{bytes_of, value_of};
    use crate::elab::error::{Call, ElabError, Then};
    use crate::report::{GOAL_CAP, TextRoom, goal_type_text_in};
    use crate::session::ArgumentPlace::{self, FromTheEnd, FromTheStart};
    w : ℕ → ℕ
    w : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
    w c d e f g i j k l = get 1 nil
    w n = get n (cons n nil)
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    })
    })
    }));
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
    };
    };
    };
  ; any : First (itself (Also X (λ low. ℕ)))
  ; shut : First (itself (Also (closed n) (λ low. ℕ)))
  ; within : L (First (itself (Also X (λ low. ℕ))))
  [] : Ts
  a : ℕ
  a_parameter : Named
  a_parameter = ?
  a_whole_type : (Word → ℕ) → ℕ
  a_whole_type = ?
  abbrev Loc : Type 0
  abbrev Named : Type 0
  abbrev one_more : L ℕ → ℕ
  abbrev Only : Type 0 → Type 0
  abbrev through : L ℕ → L ℕ
  abbrev twice : L ℕ → L ℕ
  an_operator : (n : ℕ) → n ≈ n
  an_operator n = ?
  applied : ℕ
  applied = one a
  args : Args
  as_it_stands : (s : L ℕ) → P (join k nil' s) zero
  as_it_stands s = ?
  at : (i : In) → At i
  at_another : (j : ℕ) (s : L ℕ) → (ops j).◌∗◌ s s ⊨ zero → ℕ
  at_another j s = ?
  b : N
  before : A
  before : A
  begins : (s t : L ℕ) → s ∗ t ⊨ size s
  begins s t = ?
  beyond : ℕ
  beyond = two.2
  both : (s : L ℕ) (b : Bool) → Both s b
  boxed : A → Boxed A
  by_cases : (s : L ℕ) → P (through s) zero
  by_cases s = ?
  carrier : Type 0
  cons : A → L A → L A
  d : ℕ × (ℕ × L ℕ)
  F : L ℕ → Type 0
  fa (vcons x (vcons y v)) = fb v
  fa (vcons x vnil) = zero
  fa : {n : ℕ} → Vec ℕ n → ℕ
  fa vnil = zero
  false : Bool
  fb (vcons x (vcons y v)) = fa v
  fb (vcons x vnil) = zero
  fb : {n : ℕ} → Vec ℕ n → ℕ
  fb vnil = zero
  fires : (s : L ℕ) → s ∗ s ⊨ size (cons zero s) → ℕ
  fires s = ?
  first-of-two : ℕ × ℕ
  first-of-two = (one.0 , two.2)
  fits : Fits 0
  gives_way : (s : L ℕ) → P (cons a (o s)) zero → P (cons a (o s)) zero
  gives_way s h = ?
  guard : ℕ → Cmd
  here : ℕ
  here : ℕ
  holds : (n : ℕ) → Holds n
  holds : (n : ℕ) → Holds n
  holds : (s : L ℕ) → Holds s
  holds : (s : L ℕ) → Holds s
  holds : n ≡ n
  in_a_field : (s : L ℕ) → record { it : s ⊨ size s }
  in_a_field s = ?
  infix 20 ◌⊨◌ ◌≈◌
  infixr 35 ◌∗◌
  inl : A → A ⊎ B
  inl : A → Either A B
  inner : In
  inr : B → A ⊎ B
  inr : B → Either A B
  inside : Loc → ℕ
  inside x = x
  it : ℕ
  kept : Kept a
  kept : Kept A a
  l : L ℕ
  left-out : Both {table} → ℕ
  left-out = λ record {{ low = p }}. a
  load : ℕ → Cmd
  Loc = L A
  matched (p , q) = a
  matched : One {table} → ℕ
  missing : Both {table}
  missing = record {{ high = r.high }}
  mod _ (P : Type 0) where\n    pub Step : {X : Type 1} → X → Type 0\n    Step x = P\n
  mul : ℕ → ℕ → ℕ
  n : ℕ
  n : ℕ
  named : a ≡ a
  named : ℕ
  named = r.lo
  named = two.low
  Named = Ty
  nil : L A
  numbered : a ≡ a
  numbered = r.0
  of : (s : L ℕ) (h : Holds s) → Of s h
  on : L ℕ → L ℕ
  one : ℕ
  one_more s = size (cons zero s)
  Only X = X
  open joins (boxed k).it use on as early
  open joins k use on as late
  open long a b c d use on as o
  open ops k use ◌∗◌, size, ◌⊨◌, Word, ◌≈◌
  open pick zero k ℕ use on
  open plain ℕ use Ty
  over_it : (s : L ℕ) → twice s ⊨ one_more s → ℕ
  over_it s = ?
  p : P n zero
  passed : L (Only A)
  passed = ?
  pattern : Both {table} → ℕ
  pattern = λ (p , q). a
  plain : ℕ
  plain = a.0
  pre : ℕ → ℕ → Type 0
  projected : ℕ
  projected = one.0
  pub a : N
  q : get (suc n) {table} ≡ a
  result : Slot
  row : Row
  s : get (suc n) {table} ≡ a
  seq : Cmd → Cmd → Cmd
  short : Both (cons a nil)
  short : One (cons a nil) → ℕ
  short = (r.low , r.high)
  short it = it.0
  shrinks : via n n n n n < n
  size : L ℕ → ℕ
  skip : Cmd
  stays : (s t : L ℕ) → s ∗ t ⊨ size s → ℕ
  stays : L (Told n n n n)
  stays = ?
  stray : Both {table}
  stray = record {{ low = r.low ; hi = r.high }}
  suc : ℕ → ℕ
  tag : Tag s
  test : ℕ → Cmd → Cmd → Cmd
  through s = on s
  too-long : Two {table}
  too-long = (two.0 , two.0 , one)
  true : Bool
  tuple : Both {table}
  tuple : One {table}
  tuple = (one , one)
  tuple = (r.low , r.high)
  twice s = s ∗ s
  two : ℕ
  Ty : Type 0
  Ty : Type 0
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)
  vnil : Vec A zero
  where
  where
  where
  where
  where
  with_a_binder : (s : L ℕ) → record { s as x : ℕ; so : s ⊨ x }
  with_a_binder s = ?
  Word : Type 0
  z : N
  zero : ℕ
  { low : First (itself (Also (Small n) (λ low. ℕ)))
  }
  × ( 0 < len s →
  ◌∗◌ : L ℕ → L ℕ → L ℕ
  ◌∷◌ : Type 0 → Ts → Ts
  ◌≈◌ : ℕ → ℕ → Type 0
  ◌⊨◌ : L ℕ → ℕ → Type 0
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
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
",
",
",
",
",
",
",
",
",
";
";
";
";
";
";
";
";
";
";
";
";
";
";
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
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
-- (`none f n` gives each row, each time that it is read, a call of its own: with `zero` the rows would share their sums)
-- (`none n` gives each row a call of its own: with `zero` the rows would share their sums)
// ------------------------------------------------------------------ a firing under a name
// ------------------------------------------------------------------ by shape
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `values/simplified.rs`).
//! A goal is shown as it is stated and then COMPUTED: a call is opened where something fires, or where that makes a long call much shorter (see
///
/// "It reads back, or says that it does not". A display can leave nothing out and still not read back: here it shows a variable that the
/// (Rattle's goals hold such chains, `c.before.before …`).
/// [`run_over`] an empty cache.
/// `a_host_chooses_how_much_of_a_goal_is_shown`.)
/// `Asked` and computes `b`, so the display's steps end within the row. The normal form opens `Asked`, never looks at `b`, and is whole.
/// `First` comes to its own argument `A`, which is what a proof has to give. It stays in an argument of a call that stays, behind another definition, and where the argument cannot be written.
/// `name'`, which is defined as `name` at those variables.
/// `three s (three s …) (three s …)`, so many calls deep: stuck on `s`, so it is shown as it stands.
/// A `let`'s value that is too wide for a line is left out, since the source has it. Not one that a type of the goal names, nor one that shows a hole or an open level; and the record keeps it.
/// A blank that waits for a hole is listed with the equation that it is to solve.
/// A call that comes to a long list stays the call, also as the tail of a list. A short one is computed, and so is what a long one is used for.
/// A call that is stuck stays a call, and its arguments are computed by the same rule. A call that has fired on one argument and waits on
/// A call that stands at many places is followed to its end once.
/// A case of `dear` has a normal form beyond the display's steps. A stuck call of it is shown without that case.
/// A case of a match at an indexed family takes the index equations by `Prim.J'`, and what that comes to is applied to the memo. At `Prim.refl` such a call has fired. It is not the
/// A case that takes a tuple apart is made a definition of its own, under a name that no text can write. A clause that fires through one has fired, and the
/// A chain of pairs that is too long for the room ends in `× …`, and its brackets are closed. No line passes the width: the closing brackets go on over
/// A chain of projections that is longer than a line is broken before a dot, so a goal that holds one has a display that leaves nothing out, and it pastes back
/// A chain that the room holds whole closes more brackets than a line has room for. They stand on lines of their own, and the display pastes back.
/// A clause has fired if what it left is one field applied to another of the same variable: that does not wait on the argument.
/// A clause has fired: of a function that is abstract and unfolds here by the `unfolding` line; where what it leaves is a bare variable, or a variable
/// a clause would fire in a part of it, while one that stands for a call of `◌<◌` is opened.
/// A computed form that has no shape and is broken over lines is still that form's one line. So the stated type stands whole under it, as under the form on one line, and
/// A computed form that is longer than what is printed of it is laid out as far as it is printed.
/// A computed form that is not shown whole does not paste back. So it takes the place of neither of the goal's other forms: the stated type stands whole under it, and
/// A definition that is abstract and does not unfold here is where the opening ends: a definition that stands for its call is opened down to that call. What the
/// A definition that stands for a call by cases is that call under another name. Where the call is stuck it stays as it was written, whatever has fired on the way:
/// A definition that stands for a call of a relation gives way to that call where a clause then fires among the call's arguments, though nothing fires at the
/// A display by shape that leaves nothing out is the type's text with line breaks in it: pasted where a type is written, lines and all, it is read as
/// A display that would leave something out gives way to the whole computed form FILLED over lines, where that leaves nothing out and fits the display's room.
/// A first branch that is a long chain does not hide the second: a part's distance is counted from its own product's first line, and not
/// A first part that has a name and is longer than all that is printed of the form still shows how it begins, its binder kept and its brackets closed. It was the
/// A folder that no other call has: the tests of this file run side by side in one process.
/// A function whose recursion goes two below is compiled through `ℕ.Below`. The recursive call that a fired clause leaves is its eliminator applied to the
/// A goal lists the projections from variables in scope that its type shows: of the computed form, or else of the normal form.
/// A goal longer than a message shows, one whose large parts repeat, a part of a goal, a premise that an equation waits for and what `rw` leaves with no last term are shown computed too, once. The equations that `cc` took stay as written, and so does a goal that names a variable bound as `_`, whose computed form a line under the refusal gives.
/// A goal that does not fit on a line is laid out by the shape of its proofs. A λ's hypothesis has a line, and what follows stands further in. Each part of a
/// A goal that is no function type and no product has nothing to lay out by shape. If its computed form is too wide for a line, it is broken over lines all the
/// A goal whose computed form is not to be had, since computing it takes more steps than a goal's small task has, still has its stated type laid out over lines where
/// A goal whose computed form takes more steps than a normal form may is still shown to its end.
/// A goal whose normal form takes nearly all of the display's own steps is recorded too. The number of rows is searched for: the last that fits just below the display's budget.
/// A goal with no display shows its normal form too, on a line under a computed form that is not whole, if the room holds it.
/// A goal's stated and computed forms do not stand TOGETHER on a line that is wider than the display, and a type in which nothing computes does not stand on one, if it can be
/// A hole at a type of `rows` rows. Each row takes some thousands of steps to compute, and computes to `Unit`.
/// A hypothesis whose line would be too wide has its type filled over lines behind its name, whether or not the goal's type names it. The lines are
/// a known fault, where this goal was 4 KB of raw eliminators).
/// A line that fits has its computed form beside it, be that shorter or not, and it may name a variable that is out of scope if the stated type does.
/// A long call gives way to what it unfolds to, if that is much shorter: a type, a term inside one, a field's type, and a type that a refusal quotes. What it gives way to does so in its turn.
/// A long call stays if the hole cannot write the shorter form: a private name, a private field, a record with one, a type out of reach, a variable that the clause does not name.
/// A long list written as a nest, `cons a (cons b …)`. Broken by its shape, each nest stands further in, and the closing brackets, all on the last line, pass the
/// A name may hold `…`. A display that holds such a name and leaves nothing out does not say that it leaves something out.
/// A name that a match defines as `inr x` is written for that value where it is handed on, and not for the same value at another type.
/// A normal form that leaves too few steps to tell its calls is shown by them all the same. (From about 120 rows on one task's steps don't hold both the normal form and what is shown, from about 240 on neither.)
/// A normal form, a line's value and a face's value that are too wide for a line are filled over lines, and those lines paste back. A normal form that
/// A part of the tuple that a λ takes apart is shown by the name that the pattern gives it, in a refusal and in what its sides compute to; not by a name that a nearer binder hides.
/// A part that is too wide for a line is broken over lines, if the display has room for them. Nothing is left out then, and the display
/// A part that is too wide for a line, and takes more than the display's room even filled, loses what stands in its innermost brackets, and the display is not
/// A part that the display's bytes end within carries a mark, though no bracket is open where they end. Without one, `× R x 0 0` of a longer call would read as the whole
/// A projection that stands on a call is no part of the call. A call by cases that has fired, to a variable, has fired though the projection now waits on that
/// A projection that waits on a call. It has not fired where the call only stands for something stuck: the call stays as it was written. It has fired where
/// A refusal about the fields of a record type with no name lists them, whatever call states the type. A long call is shown computed, and a short one as it is stated, with what it computes to behind a dash.
/// A refusal holds the part that a host wants of the innermost goal around it: at a comparison that waited, inside a step's argument, and at each of two steps that do not fit. A part of which a
/// A refusal that quotes one long type shows it computed, whichever rule refuses, the compiler of matches among them. Of two wrong parts the first keeps its own type. A short type stays, and
/// A run of arrows stands in one column, as a chain of pairs does, and what follows its last arrow two columns further in. So a row of hypotheses takes
/// A run's own step limit, where it is below the display's budget, is another matter: what a goal then shows holds for that limit only. A
/// A short call stays, whatever its implicit arguments, numerals and block are. So does one whose body says or prints no less, and a call by cases that is stuck.
/// A side that names no variable shows what it computes to, also where that takes more than the display's own steps. A side that names one does not.
/// A small verification condition: a function by cases on the command, in continuation style, that computes a type.
/// A stated type that is too wide for a line is filled over lines under the computed form, whole, and those lines paste back. One that fits a
/// A system under two faces is written under the first, or it would be read against that.
/// A tactic that has found nothing quotes the type as it is stated. If that is long, and much shorter when computed, a line shows it computed.
/// A tuple whose components' types are listed, its n-th component, and a relation that is stated of such a tuple through functions that choose
/// A type whose display would take more bytes than `antt check` shows of one text is shown equally far down each branch, as one with too many lines is. So a long first
/// A β step and a projection are no reason to open a definition: they move what is there, and compute nothing. So a definition that applies an argument that is
/// a λ or a path, or projects one that is a tuple, stays. And a name gives way to another name alone: a definition that stands for a product stays, though
/// A λ whose body is written as an equation or a product states something: clauses fire under it.
/// abstract definition's own body would do with its arguments is not asked, nor whether it is one by cases. Where it unfolds, it is a definition like any other.
/// An eliminator that a definition's text writes over a stuck call is stuck too, and is no clause that has fired: not even where the call under it has come to a
/// An inferred argument that a definition's body shares is computed as if it were written out there.
/// another counts as stuck: `ltb i 2`, not the eliminator that is left of it.
/// applied, on which nothing waits. A call that a fired clause leaves is shown under the function's own name, not under that of the definition
/// are opened where a proof's next step hangs on them, and what is stuck on a variable keeps its name (`len s`, `0 < len s`).
/// Arrows and products that nest in one another step in at each nesting, and a run of arrows inside a part stands in that part's column.
/// As many brackets are closed as are opened, of each kind.
/// Beside a short form the one with its long calls left alone is not read to its end.
/// Beside the two indices of a constructor that lands at another index, the long type that was expected is shown computed too.
/// branch leaves the second in sight in what the check prints.
/// clause does not name. A line under it says so, and the record names the variable.
/// coercion is stuck. The call stays, and if nothing else fires there is no computed form.
/// computed form that it cuts short is not recorded.
/// definition stays. With a small tuple the clause is found.
/// Definitions for a row of 100 conditions, `Row s hundred`. Each is `Asked s b`, which stands for `asks`, and its `b` takes thousands of steps to compute. The computed form keeps
/// display by shape stays. (So it does where the form was not reached to its end, or the record cuts it: `a_long_condition_is_shown_as_far_as_the_steps_reach`,
/// Each of `names` is a hole's name, the binders that it stands under and their variables. Its computed form must read back: it is pasted as the type of
/// fields of two variables, an item that the host does not name and two types that differ inside a mark stay as they are, and so does everything without the option.
/// filled from the term that it is printed from. And one in whose type a blank stands twice, which is then bound once by a `let` or written out, whichever text stands.
/// fits a line, but not behind the stated type, has a line of its own; so have a line's type under its value, and each face.
/// frames wait there than stand on the call (`bare`). Here an argument of `put` is needed by nothing, and takes more steps than a goal has. A call that is left stuck is shown (`left`).
/// from it.
/// Fueled code computes to more than can be shown: the goal is shown as it is stated.
/// head. It goes no further: `◌<◌` stays. With variables for arguments nothing fires, and the definition stays.
/// helped: a reader's tool may cut a check's lines, with no mark where one goes on. A goal with nothing to compute, whose type as it is stated is too wide for a line, has a display too: by its shape, or filled. And a display that
/// here a clause of `ltb`, on which `T` waits. Written in the open, the stuck call's arguments are computed.
/// In an argument of a call that stays: no clause fires under a λ whose body is code, and a bare name stays.
/// is not cut short as under a display by shape. (Until a chain of projections could be broken, such a goal stood on one line, with its stated type whole.)
/// line stays on it.
/// lines of their own.
/// little more than on one line: a break and a margin for each. The display pastes back.
/// memo too, and is displayed as the call.
/// name is not shown.
/// No clause has fired: where the outer of two nested patterns has matched and the inner waits; where a pattern has only taken a tuple apart; where a
/// Nor of the function's own call, unless a nearer binder hides the function.
/// Nor where the type binds a variable of its own by the name of a variable of the context that it does not mention.
/// Of a chain of definitions, all are opened down to the last whose opening lets a clause fire: also where the first one's own step lets none fire.
/// Of several wrong parts, each refusal shows its long terms computed.
/// of statements owes, does not drift. A tuple of five and four nested pairs are different types, and are shown differently.
/// Of the calls on the way to a long list, a long one gives way to a much shorter one, and one that the place cannot write to the next.
/// one line `…`, which showed less than the goal on one line had.
/// One run over `src` and the cache at `dir`, under the step limit `steps` if one is given. Under `plain` no eliminator is shown as a call, so
/// out, the parts round them keep their lines, and the display pastes back.
/// part is wanted gives way to it. Outside such a goal, and with no host's wish, it holds none.
/// part. (With 3,445 parts before it, the 65,486 bytes end within `R`'s call of 31 arguments. If that shifts, the first assertion says so.)
/// parts that is no last part.
/// Past column 96 an arrow adds no margin: what follows the last arrow of a run stands in the run's own column. A product still adds four columns at each nesting.
/// pastes back.
/// room. Beyond that a function type shows its hypothesis and `→ …`, and a product `× …`.
/// same.
/// Several lines are broken. Each keeps what the layout wrote behind it, and the display pastes back.
/// shows no `X`, and pastes back. This is the common case: an author seldom binds an implicit argument.
/// shows; not of the recursive call that a clause has left.
/// So is a hypothesis whose type is decided only after the hole is met, and is short until then: its line is printed again when the declaration has ended, and is
/// stands for. So does one that makes a record, under a projection to a field that is a type.
/// still made whole. So the computed form alone meets a limit.
/// stuck call, though something in the memo is waited on: `Prim.J'` matches on its proof alone (a call that carries an equation waits on its proof alone;
/// Such a goal has a display only if that leaves nothing out. One line that is cut for width would show less than the form on one line does.
/// that cannot be broken within what is left, by its shape or filled, is cut by its brackets, as before.
/// that holds its body.
/// that is too wide for one. (It stood on one line.) What such a layout shows and the hole cannot write is told under it, as under any other.
/// the call is a record.
/// The computed form of the goal of `p`, and the steps that it took.
/// The condition of a piece of code is computed: each call of `wp` fires on the code, `Computes` and `branch`, which only stand for a Π and a Σ,
/// The display's own steps are the same in every run. So a goal whose computed form they cut short is recorded like any other.
/// The greatest step limit of a run that is below the display's own budget.
/// The limit is searched for: the greatest at which the computed form is cut. The normal form drops what is dear, so at that limit it is
/// The line does not cry wolf. `X` is out of scope at the hole, and stands in the term, but only in `len`'s implicit argument, which the text leaves out. The display
/// The line of a `tcoe` keeps its data type's name where a `let` has the line, or its head, for its definition.
/// The line of a `tcoe` stops at the family's parameters, also before an implicit or an instance index, and the printed goal reads back. The first parameter is a block's, which is not written.
/// The lines of the display by shape of `name`'s one goal.
/// The long sides of a mismatch are shown computed in their places, one that holds an open blank too. Where they differ is said of what is shown, and their normal forms are not quoted again.
/// the normal form too, and both paste back.
/// The note on what a form's calls are stuck on is made by one copier: one for each of the thousands of calls here takes far longer than this test allows.
/// The plain reading has them as stated. Where the message speaks of a variable or a blank that computing drops, the sides stay, and are told computed in front.
/// The same where the variable that is waited on stands in an EARLIER argument of `Prim.J`: its endpoints.
/// The search for a call that a fired clause has left computes nothing where it cannot find one: no eliminator waits in what the chain of calls has come to (`none`), or no more
/// The stated type stands cut short under it. Where that form is too long, the
/// The stuck call of `len` takes those steps in computing what it waits on. A second reading finds the clause of `walk` that fires in its argument.
/// the task that makes the goal's normal form ends with the normal form.
/// the type of the goal. Among the parts: named ones, one of them a function; a part in brackets before another part; a product with named
/// the type's text with line breaks in it. One that fits its line stays on it.
/// This rule opens only a definition that stands for a type. One that makes a term stays, though a clause would fire among the arguments of the call that it
/// through the lines of the parts before it.
/// To see whether a clause fires has steps of its own. Here it reads a tuple of 2¹³ parts before it would come to the clause that fires, and they run out: nothing was found, and the
/// tuple as well, to which a projection comes.
/// tuple has a line. A pair that is the last part of a pair goes on in the same column behind `× ( `, so a chain of pairs, which is what a run
/// Two runs over one cache, at the default limits: the first records `r`, and the second takes it from the record and shows the same.
/// type is an empty record, and `tt` is all that can be written there. In an argument it stays.
/// Under a host's option, what is passed on to its generated items is one mark, in a goal and in a refusal, and the goal says that it does not paste back. An instance, a short run,
/// variable by a projection.
/// variable. One that is stuck stays, with the projection on it. On a call that makes a tuple the projection itself has fired.
/// What a goal waits for is told also of a call that waits on a definition that does not unfold, of a test in the computed form, and of a call that only the unfolded form
/// What an opened name computes to is printed by that name again, and a definition over it stays unless a clause fires.
/// What fires inside one of the definition's own arguments is no reason to open it: it fires under the name too. That holds of a part of an argument that is a
/// What is not done: these stay as they are written, though a clause of `len` would fire.
/// what it computes to is told after it.
/// What one run says of `r`.
/// What the display's steps do not reach is left out, and the rest is shown: the first things that a long condition asks come first.
/// Where a call comes to a variable's projections, an argument that it never looks at is not computed, however dear it is: the goal is shown to its end.
/// Where nothing fires the computed form reads as the type does, and is not said: the goal shows its normal form, as it did.
/// Where the room does not do for every line that is too wide, the last line is broken first, which is the conclusion; then the others from the top. A line
/// Where the steps go into measuring calls, the goal is read again without, and a statement under a λ is still computed.
/// Where the type alone tells how a proof begins, a definition that stands for a record type is opened, as one that stands for a Π or a Σ is: the unit
/// Where there are too many lines, every branch is shown equally far: as many lines down from the first line, counted along its own way, as fit the
/// whole.
/// width. So the display's wide lines are filled: as many words on a line as fit, every line but the first at one margin. Nothing is left
/// would leave something out gives way to the whole type filled over lines, and not to the whole on one line.
a : (f : L ℕ → L ℕ → ℕ) → f (rep 64 0) (rep 2 0) ≡ len (rep 64 0)
a : (k : ℕ) → T (ltb 0 (shut k))
a : (l : L ℕ) (i : ℕ) → In (ℕ ∷ L ℕ ∷ []) (suc zero) (λ u. u.0) (λ x. x) (i , (l , tt))
a : (P : ℕ → Type 0) (x : ℕ) (xs : L ℕ) → All P (cons x xs) → All P xs → P x
a : (s : L ℕ) → {}Holds s
a < b = T (ltb a b)
a = ?
a = ?
a = ?
a = ?
a f = ?
a k = ?
a l i = ?
a P x xs h t = ?
a s = λ (((x, xs), n), e). e
a-call-hides-it : (a b : ℕ) → shut (same a) ≡ zero → get 0 (cons (pick a b) {table}) ≡ get 0 {table}
a-call-hides-it a b h = rw h
abbrev add : ℕ → ℕ → ℕ
abbrev After : Type 0 → Bool → Type 0
abbrev After : {{A B : Type 0}} (N : Type 0) → Same N (A × B) → Type 0
abbrev all : (ℕ → Bool) → L ℕ → Type 0
abbrev All : ℕ → ℕ → ℕ → ℕ → Type 0
abbrev Also : (A : Type 0) → (A → Type 0) → Type 0
abbrev ap : {A B : Type 0} (f : A → B) {a b : A} → a ≡ b → f a ≡ f b
abbrev ARowUnderANameThatIsLongEnoughToHaveTheGoalLaidOutInLinesAndNotOnOneLineOfAHundredAndSixtyBytes : Type 0
abbrev Asked : Fn → ℕ × ℕ × ℕ → Type 0
abbrev Asked : L ℕ → Bool → Type 0
abbrev At : zero ≡ zero → 𝕀 → Type 0
abbrev at_zero : zero ≡ zero
abbrev Behind : ℕ → Type 0
abbrev Big : (Q : ℕ → Type 0) (s : L ℕ) → (W Q s → {arrows}Type 0) → Type 0
abbrev Big : L ℕ → Type 0
abbrev Both : L ℕ → Type 0
abbrev both : ℕ → ℕ × ℕ
abbrev boxed : ℕ → Boxed
abbrev branch : Bool → Type 0 → Type 0 → Type 0
abbrev carry : (A : 𝕀 → Type 0) → A 0 → A 1
abbrev Cases : L ℕ → Type 0
abbrev cnt : ℕ → ℕ → ℕ
abbrev code : L Cmd
abbrev Computes : Cmd → Type 0
abbrev dbl : ℕ → ℕ
abbrev dear : ℕ → ℕ
abbrev Deep : ℕ → Type 0
abbrev Deep : ℕ → Type 0
abbrev Dep : L ℕ → Type 0
abbrev Dom : {A : Type 0} → (A → A) → Type 0
abbrev down : ℕ × ((ℕ → ℕ) × ℕ) → (ℕ → ℕ) × ℕ
abbrev Down : ℕ → Type 0
abbrev Drops : ℕ → ℕ → ℕ → ℕ → Type 0 → Type 0
abbrev either : Bool → ℕ × L ℕ → ℕ × L ℕ
abbrev Ev : ℕ → L ℕ → Type 0
abbrev even : ℕ → Bool
abbrev even : ℕ → Bool
abbrev even : ℕ → Bool
abbrev even : ℕ → Bool
abbrev even : ℕ → Bool
abbrev even : ℕ → Bool
abbrev f : (ℕ → ℕ) → ℕ → ℕ
abbrev f : ℕ → L ℕ → ℕ
abbrev far : ℕ
abbrev Far : ℕ → L ℕ → Type 0
abbrev first : Bool → Out → ℕ
abbrev First : {A : Type 0} {B : A → Type 0} → ((a : A) × B a → (a : A) × B a) → Type 0
abbrev First : ℕ × ℕ → Type 0
abbrev First : ℕ × ℕ → Type 0
abbrev first : ℕ → ℕ → ℕ
abbrev Fits : ℕ → ℕ → Type 0
abbrev Flat : L ℕ → Type 0
abbrev fst : ℕ × ℕ → ℕ
abbrev fst : ℕ × ℕ → ℕ
abbrev G : Type 0
abbrev G : ℕ → Type 0
abbrev get : (n : ℕ) (K : Ts) → Tys K → nth n K
abbrev get : ℕ → L (L ℕ) → L ℕ
abbrev Gone : L ℕ → Type 0
abbrev Held : ℕ → Type 0
abbrev Hold : Type 0 → ℕ → Type 0
abbrev hold : ℕ → ℕ
abbrev hundred : ℕ
abbrev In : (K : Ts) (n : ℕ) → (Tys K → ℕ) → (nth n K → L ℕ) → Tys K → Type 0
abbrev Inner : L ℕ → Type 0
abbrev inner : ℕ × L ℕ → ℕ × L ℕ
abbrev Is : ℕ → L ℕ → Type 0
abbrev ite : Bool → ℕ → ℕ → ℕ
abbrev joins : ℕ → One
abbrev kept : (A C : Type 0) → Bool → Either A C → Either A C
abbrev Last : ℕ → L ℕ → Type 0
abbrev len : {A : Type 0} → L A → ℕ
abbrev less : ℕ → ℕ → ℕ × Type 0
abbrev Long : L ℕ → Type 0
abbrev Long : L ℕ → Type 0
abbrev Long : {X : Type 0} → L X → Type 0
abbrev long : ℕ → ℕ → ℕ → ℕ → One
abbrev Longer : L ℕ → L ℕ → Type 0
abbrev ltb : ℕ → ℕ → Bool
abbrev made : Mag → Mag
abbrev makes : L ℕ → Carried
abbrev makes : L ℕ → ℕ × ℕ
abbrev Many : L ℕ → Type 0
abbrev Many : Type 0
abbrev Many : ℕ → L ℕ → Type 0
abbrev Many : ℕ → ℕ → Type 0
abbrev Mid : L ℕ → Type 0
abbrev Mine : Type 0
abbrev mk : ℕ → ℕ × Bool
abbrev model : ℕ → ℕ → ℕ → ℕ → record { now : L ℕ; then : ℕ }
abbrev more : L ℕ → L ℕ
abbrev More : ℕ → L ℕ → Type 0
abbrev more : ℕ → L ℕ → ℕ
abbrev mul : ℕ → ℕ → ℕ
abbrev mul : ℕ → ℕ → ℕ
abbrev N : Type 0 → ℕ → Type 0
abbrev Named : L ℕ → Type 0
abbrev Named : L ℕ → Type 0
abbrev Named : ℕ → ℕ → Fn → ℕ → ℕ → Type 0
abbrev nat : Row
abbrev Need : {{n : ℕ}} → n ≡ zero → Type 0
abbrev Nest : L ℕ → Type 0
abbrev none : (ℕ → ℕ) → ℕ → ℕ
abbrev none : ℕ → ℕ
abbrev not : Bool → Bool
abbrev Nothing : ℕ → Type 0
abbrev nth : ℕ → Ts → Type 0
abbrev odd : ℕ → Bool → Bool
abbrev on : Slot → Row
abbrev onto : ℕ → L ℕ → L ℕ
abbrev ops : ℕ → Ops
abbrev other : (A B C : Type 0) → B → Either A C → Either B C
abbrev Outer : L ℕ → Type 0
abbrev Own : N → Type 0
abbrev P : ℕ × ℕ → Type 0
abbrev Pair : L ℕ → Type 0
abbrev pair : ℕ × L ℕ → ℕ × (ℕ × L ℕ)
abbrev pair : ℕ → L (L ℕ)
abbrev pair : ℕ → L (L ℕ)
abbrev Pair : ℕ → Type 0
abbrev pair : ℕ → ℕ → ℕ × ℕ
abbrev Pick : Bool → Type 0
abbrev Pick : L ℕ → Type 0 → Type 0
abbrev Pick : L ℕ → Type 0 → Type 0
abbrev pick : ℕ × L ℕ → ℕ × ℕ
abbrev pick : ℕ → ℕ → Type 0 → One
abbrev pick : ℕ → ℕ → ℕ × ℕ × ℕ
abbrev plain : Row → Slot
abbrev plain : Type 0 → One
abbrev plus : ℕ → ℕ → ℕ
abbrev plus : ℕ → ℕ → ℕ
abbrev plus : ℕ → ℕ → ℕ
abbrev pred : ℕ → ℕ
abbrev pred : ℕ → ℕ
abbrev pub By : (A B C : Type 0) → Dec A → Type 0\nBy A B C (yes a) = B\nBy A B C (no n) = C\n
abbrev pub Field : R → N → N → N → N → Type 0
abbrev pub Index : {n : N} → P n → N → N → N → N → Type 0
abbrev pub Literal : N → N → N → N → N → N → N → N → Type 0
abbrev pub made : N → N → N → N → N → N → R
abbrev pub Name : N → N → N → N → Type 0
abbrev pub Of : (A B C : Type 0) → Dec A → Type 0\nOf A B C d = By A B C d\n";
abbrev pub Reach : N → N → N → N → N → N → N → N → N → N → Type 0
abbrev pub Shown : R → N → N → N → N → Type 0
abbrev r : R
abbrev ref : Slot → Slot
abbrev Rel : L ℕ → Type 0
abbrev Rel : L ℕ → Type 0
abbrev Rel : L ℕ → Type 0
abbrev Res : Sig → Type 0
abbrev rest : {A : Type 0} → L A → L A
abbrev Row : (ℕ → ℕ) → ℕ → Type 0
abbrev Row : L ℕ → ℕ → Type 0
abbrev Row : ℕ → Type 0
abbrev runs : Bool → Cmd → Type 0
abbrev Same : L ℕ → L ℕ
abbrev Same : Type 0 → Type 0 → Type 1
abbrev same : {{A : Type 0}} → Same A A
abbrev same : ℕ × L ℕ → ℕ × L ℕ
abbrev same : ℕ → ℕ
abbrev Same : ℕ → ℕ → Type 0
abbrev Second : L ℕ → Type 0
abbrev second : ℕ → ℕ → ℕ → ℕ
abbrev second : ℕ → ℕ → ℕ → ℕ → L ℕ → L ℕ
abbrev second : ℕ → ℕ → ℕ → ℕ → ℕ
abbrev Short : In → Type 0
abbrev sig : Sig
abbrev Small : L ℕ → Type 0
abbrev Small : ℕ → Type 0
abbrev stands : Mag → Mag
abbrev stuck : ℕ → ℕ → ℕ → ℕ → ℕ
abbrev T : Bool → Type 0
abbrev table : L ℕ
abbrev Tail : {{A B : Type 0}} (N : Type 0) → Same N (A × B) → Type 0
abbrev ten : ℕ → ℕ
abbrev Three : L ℕ → Type 0
abbrev Through : ℕ × ℕ → Type 0
abbrev times : ℕ → ℕ → ℕ
abbrev times : ℕ → ℕ → ℕ
abbrev times : ℕ → ℕ → ℕ
abbrev Told : ℕ → ℕ → ℕ → ℕ → Type 0
abbrev ToShut : Type 0
abbrev twice : Bool → (L ℕ → Type 0) → L ℕ → Type 0
abbrev twice : Cmd → Cmd
abbrev twice : ℕ → ℕ
abbrev twice : ℕ → ℕ
abbrev Two : L ℕ → Type 0
abbrev Two : L ℕ → Type 0
abbrev Tys : Ts → Type 0
abbrev unless : Bool → Type 0
abbrev upd : ℕ × L ℕ → ℕ → ℕ × L ℕ
abbrev uses : ℕ → Bool → ℕ
abbrev via : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
abbrev W : Out → Type 0
abbrev when : Bool → Type 0 → Type 0
abbrev Wide : L ℕ → Type 0
abbrev Wide : L ℕ → Type 0
abbrev Wide : L ℕ → Type 0
abbrev Wide : {A : Type 0} → A → Type 0
abbrev Within : (K : Ts) (n : ℕ) → (Tys K → ℕ) → (nth n K → L ℕ) → Tys K → Type 0
abbrev wp : Cmd → L ℕ → (L ℕ → Type 0) → Type 0
abbrev wrap : ℕ × L ℕ → (ℕ × L ℕ) × ℕ
abbrev z : ℕ × ℕ → Bool
abbrev zeros : ℕ → L ℕ
abbrev ◌<◌ : ℕ → ℕ → Type 0
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
abstract : (q : ℕ × L ℕ) (v i : ℕ) → i < len (hidden q v).1
abstract q v i = ?
add (suc n) m = suc (add n m)
add (suc n) m = suc (add n m)
add (suc n) m = suc (add n m)
add zero m = m
add zero m = m
add zero m = m
after (cons f fs) w = f w
After A b = Pick b
After N _ = N
after nil w = w
again : (p : ℕ × L ℕ) (i : ℕ) → i < len (wrap p).0.1
again p i = ?
All a b c d = L (a ≡ b × c ≡ d)
All P (cons x xs) = P x × All P xs
all p (cons x xs) = when (p x) (all p xs)
All P nil = Unit {0}
all p nil = ℕ
Also A B = (a : A) × B a
ap f p = λ i. f (p i)
ap f p = λ i. f (p i)
app (cons x xs) t = cons x (app xs t)
app nil t = t
applied : (b : Bool) (n : ℕ) → when b (Twice (λ k. k) n)
applied : (Q : L ℕ → Type 0) (s : L ℕ) → (zero < len (cons zero s)) × wp skip s Q
applied b n = ?
applied Q s = ?
argument : (w : ℕ) → Fits w (twice (suc zero))
argument w = ?
ARowUnderANameThatIsLongEnoughToHaveTheGoalLaidOutInLinesAndNotOnOneLineOfAHundredAndSixtyBytes = Row (times (ten zero) (ten zero))
Arrows (suc n) s = (zero < len s) → Arrows n s
Arrows zero s = len s ≡ len s
Asked g a = g.pre a.0 a.2
Asked s b = {asks}
At p i = p i ≡ zero
at_zero = λ i. zero
a…b = zero
b : (f : L ℕ → ℕ) (xs : L ℕ) → f (cons 1 (rep 70 0)) ≡ f (more (cons 1 xs))
b : (p : ℕ × L ℕ) (i : ℕ) → i < len (get (suc zero) (ℕ ∷ (ℕ × L ℕ) ∷ []) (i , (p , tt))).1
b : (p : ℕ → Bool) (x : ℕ) (xs : L ℕ) → all p (cons x xs)
b : (P : ℕ → Type 0) {x : ℕ} (xs : L ℕ) → All P (cons x xs) → ℕ
b : (Q : ℕ → Type 0) (s : L ℕ) (R : W Q s → {arrows}Type 0) → Big Q s R
b : (s : L ℕ) → Flat (cons zero (cons zero s)) × Nest (cons zero (cons zero s))
b : (s : ℕ) → (m : ℕ) × m ≡ s → ℕ → s ≡ 3
b : ({s} : L ℕ) → Big {s}
b : Computes (seq (guard zero) (load zero))
b = ?
b = ?
b f xs = ?
b p i = ?
b p x xs = ?
b P xs h = ?
b Q s R = ?
b s = λ (m, e). λ m. e
b {s} = ?
bare : (n : ℕ) → {}
bare : (x y : ℕ) (s : L ℕ) → len (cons zero s) ≡ ite true x y
bare n = ?
bare x y s = ?
base = zero
Behind n = First (itself (Also (Small n) (λ low. ℕ)))
below : (b : Bool) (n : ℕ) (s : L ℕ) → when b (Ev n s)
below b n s = ?
beside : (b : Bool) (s : L ℕ) → made b (λ n. T (even (dear (dear (suc zero)))) × (n ≡ n)) × (len (cons zero s) ≡ zero)
beside b s = ?
beyond : (b : Bool) (k : ℕ) (s : L ℕ) → when b (Held (f (suc k) s))
beyond b k s = ?
Big Q s R = (p : {wide}) × R p{zeros}
Big s = (p : {wide}) × Kept p
blank : (ℕ × ℕ) × ℕ → ℕ
blank : ℕ
blank = eat ℕ zero
blank = λ ((a, _), c). let y : a ≡ c = _ in c
body : (n : ℕ) → Fits (suc (suc zero)) n
body n = ?
Both (cons x xs) = record {{ low : x ≡ x ; high : x < suc x }}
both (suc n) = (n , n)
both : (b : Bool) (s : L ℕ) → when b (Both s)
both : {a : ℕ} → pred a ≡ pred a → a ≡ 3 → ℕ
both b s = ?
Both nil = Unit {{0}}
both p e = 0
Both s = ((zero < len s) → (suc zero < len s) → (suc (suc zero) < len s) → (len s ≡ len s) × (len s ≡ len s)) × ((zero < len s) → (suc zero < len s) → len s ≡ len s)
Both s = One (len (cons zero s)) (cons (suc zero) s)
both zero = (zero , zero)
bound : (c : Out) → L ((d : Out) → d.n ≡ c.n)
bound c = ?
boxed k = record { it = k }
branch b X Y = (T b → X) × (T (not b) → Y)
by-cases : (b : Bool) (s : L ℕ) → when b (Cases s)
by-cases b s = ?
by-cc : (a b : ℕ) → get (get 0 (cons 0 {table})) (cons a {table}) ≡ b
by-cc a b = cc
by-rw : (a b : ℕ) → suc a ≡ b → get 0 {table} ≡ get 1 {table}
by-rw a b h = rw h
by_where : (a b : ℕ) → suc a ≡ b → ℕ
by_where a b h = let e : get 0 (cons (w a) {table}) ≡ get 1 {table} = rw h in a
by_wide : (a b : ℕ) → suc a ≡ b → ℕ
by_wide a b h = let e : get 0 (cons (w {nine}) {table}) ≡ get 1 {table} = rw h in a
c : (f : L (L ℕ) → ℕ) → f (pair 1) ≡ 0
c : (x : Bool) → unless x
c f = ?
c s i = ?
c x = ?
carry A a = coe 0 1 (i. A i) a
cases (suc k) = ℕ
cases : (n : ℕ) → stuck n n n n < n
cases : ℕ → Type 0
cases n = ?
Cases s = cases (len (cons zero s))
cases zero = ℕ
Chain (suc n) s = (zero < len s) × Chain n s
Chain (suc n) s = (zero < len s) × Chain n s
Chain zero s = len s ≡ len s
Chain zero s = len s ≡ len s
closed : ℕ → Type 0
closed n = ℕ
cnt (suc n) x = add (cnt n x) (cnt n (suc x))
cnt zero x = x
code = cons skip (cons (load 1) (cons (guard 2) nil))
coercion : (A : 𝕀 → Type 0) (a : A 0) (P : A 1 → Type 0) (s : L ℕ) → P (carry A a) × (zero < len (cons zero s))
coercion A a P s = ?
computed : (c d : Out) → first true c ≡ first false d
computed c d = ?
Computes c = (s : L ℕ) → wp c s (λ s'. len s' ≡ len s)
const BELOW: u64 = crate::elab::NF_GOAL_STEPS - 1;
const LONG: &str = "base : ℕ
const MORE: &str = "\
const PRE: &str = "\
const THREE: &str = "abbrev three : L ℕ → L ℕ → L ℕ → L ℕ
const TUPLES: &str = "\
control l i = ?
d : (x : ℕ) (xs : L ℕ) → len (cons x xs) ≡ x
d : Computes (test zero (test (suc zero) (test zero (load zero) (load zero)) (test zero (load zero) (load zero))) (test (suc zero) (test zero (load zero) (load zero)) (test zero (load zero) (load zero))))
d = ?
d s = ?
d x xs = ?
data ANameThatFillsAPrintWithinAHundredLayersOfItsOwnApplication (A : Type 0) : Type 0 where
data At : In → Type 0 where
data Bool : Type 0 where
data Both : L ℕ → Bool → Type 0 where
data Boxed (A : Type 0) : Type 0 where
data Cmd : Type 0 where
data Fits : ℕ → Type 0 where
data Holds : ℕ → Type 0 where
data Holds : ℕ → Type 0 where
data Is (n : ℕ) : Type 0 where
data Is {A : Type 0} (a : A) : Type 0 where
data Kept (A : Type 0) (a : A) : Type 0 where
data L (A : Type 0) : Type 0 where
data Lt : ℕ → ℕ → Type 0 where
data Of : (s : L ℕ) → Holds s → Type 0 where
data P (n : ℕ) : ℕ → Type 0 where
data P : ℕ → ℕ → ℕ → Type 0 where
data Q {{ℓ}} (n : ℕ) : Type 0 where
data Tag {X : Type 0} (s : L X) : Type 0 where
data Ts : Type 1 where
data V : ℕ → Type 0 where
data With (P : ℕ → Type 0) : Type 0 where
data {} : Type 0 where
data ℕ : Type 0 where
data ◌⊎◌ (A B : Type 0) : Type 0 where
dbl (suc n) = suc (suc (dbl n))
dbl (suc n) = suc (suc (dbl n))
dbl : ℕ → ℕ
dbl zero = zero
dbl zero = zero
dear n = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl n)))))))
Deep (suc n) = Box (Deep n)
Deep (suc n) = Box (Deep n)
Deep (suc n) s = (zero < len s) → (len s ≡ len s) × Deep n s
Deep zero = ℕ
Deep zero = ℕ
Deep zero s = len s ≡ len s
Dep s = (x : ℕ) × (f : ℕ → ℕ) × (T (ltb x (len s)) ⊎ T (ltb (f x) (len s))) × ((y : ℕ) × (f y < len s) × (len s ≡ len s)) × (len s ≡ len s)
Dom {A = A} f = A
done : {n : ℕ} → Seq n nil
done {n = n} = record { holds = λ i. n }
Down (suc n) = Down n
down (suc n) k = down n k
down : (l : L ℕ) (i : ℕ) → Within (ℕ ∷ L ℕ ∷ []) (suc zero) (λ u. u.0) (λ x. x) (i , (l , tt))
down c = (c.1.0, c.0)
down l i = ?
Down zero = Mine
down zero k = k
Drops a b c d A = a ≡ b
e : (b : Bool) (s : L ℕ) → made b (λ n. len (cons n s) ≡ n)
e : (b : Bool) (s : L ℕ) → when b (E s)
e : (j k m : ℕ) → T (ltb 0 (shut j)) × T (ltb 0 (shut k)) × T (ltb 0 m)
e : (s : L ℕ) → Three s
e : (s : L ℕ) → Two s
e : (s : L ℕ) → Wide s
e : (s : L ℕ) → Wide s
e : (s : L ℕ) → Wide s
e : (s : L ℕ) → zero < len (cons zero s)
e = ?
e = ?
e = ?
e = ?
e = ?
e b s = ?
e b s = ?
e j k m = ?
E s = (elim (len s) [ zero ↦ true | suc k ↦ false ]) ≡ true
e s = ?
eat : {r : Row} → (on (plain r)).Ty → r.Ty → ℕ
eat x y = zero
either false p = (zero , nil)
either true p = p
elsewhere : (A B C : Type 0) (b : B) (K : Either B C → Type 0) (e : Either A C) → K (other A B C b e)
elsewhere A B C b K (inl a) = ?
elsewhere A B C b K e = ?
empty : L ℕ → Type 0
empty s = len s ≡ zero
Ev n s = evenT n (len (cons zero s))
even (suc (suc n)) = even n
even (suc (suc n)) = even n
even (suc (suc n)) = even n
even (suc (suc n)) = even n
even (suc n) = not (even n)
even (suc n) = not (even n)
even (suc zero) = false
even (suc zero) = false
even (suc zero) = false
even (suc zero) = false
even zero = true
even zero = true
even zero = true
even zero = true
even zero = true
even zero = true
evenT (suc (suc n)) k = evenT n k
evenT (suc zero) k = ⊥
evenT zero k = k ≡ zero
f (suc k) s = plus k (len (cons zero s))
f : (s : L ℕ) → len (cons zero s) ≡ len s
f g m = elim (g zero) as (λ _. ℕ) [ zero ↦ m | suc k ↦ k ]
f s = ?
f zero s = zero
far (cons x xs) = {}far xs{}
far : (b : Bool) (n : ℕ) (s : L ℕ) → when b (Far n s)
far : Down (twice (twice (twice (twice (twice (twice (twice (twice 8)))))))) → ℕ
far = {far}
far b n s = ?
Far n s = {lets}Keep a{depth} (len (cons zero s))
far nil = zero
far x = x
field : (f : L ℕ → ℕ) (a b : ℕ) → f (model a b a b).now ≡ 0
field : (r : R) → Box (Field r r.a r.a r.a r.a)
field f a b = ?
field r = ?
Field r a b c d = P r.b
fields : (n : ℕ) (r : Both n) → ℕ
fields n r = ?
first a b = a
first false c = c.n
First p = p.0 ≡ zero
First p = p.0 ≡ zero
first true c = c.inner.a
First {A = A} f = A
Fits w n = n ≡ twice w
Flat s = (zero < len s) × (suc zero < len s) × (suc (suc zero) < len s) × (suc (suc (suc zero)) < len s) × (len s ≡ len s)
fn a_beta_step_or_a_projection_opens_no_definition() {
fn a_binder_of_the_types_own_is_not_taken_for_a_variable_of_the_context() {
fn a_blank_under_a_hole_is_listed_with_its_equation() {
fn a_call_at_many_places_is_weighed_once() {
fn a_call_that_carries_an_equation_has_fired_at_refl_whatever_it_is_then_applied_to() {
fn a_call_that_carries_an_equation_has_fired_at_refl_whatever_its_case_waits_on() {
fn a_call_that_comes_to_a_long_list_stays_the_call() {
fn a_call_that_leaves_a_field_applied_to_another_has_fired() {
fn a_call_under_a_projection_has_fired_if_it_has_come_to_a_variable() {
fn a_chain_is_opened_down_to_the_last_link_whose_opening_lets_a_clause_fire() {
fn a_chain_of_projections_longer_than_a_line_is_broken() {
fn a_chain_that_is_too_long_ends_in_a_mark() {
fn a_clause_fires_through_a_case_that_antt_made_a_definition() {
fn a_closed_refusal_shows_a_value_that_is_dear_to_compute() {
fn a_computed_form_keeps_the_opened_names() {
fn a_computed_form_that_is_stopped_and_has_no_shape_gives_way_to_the_stated_type() {
fn a_computed_form_that_the_runs_own_limit_cuts_short_is_not_recorded() {
fn a_deep_nest_is_filled_and_the_goal_keeps_its_lines() {
fn a_definition_that_hands_on_an_argument_gives_way_where_a_proof_begins() {
fn a_definition_that_makes_a_term_stays() {
fn a_definition_that_stands_for_a_record_type_is_opened_where_a_proof_begins() {
fn a_definition_that_stands_for_a_stuck_call_by_cases_stays() {
fn a_display_is_made_to_fit_what_a_check_shows() {
fn a_display_that_leaves_something_out_gives_way_to_the_whole_filled() {
fn a_fact_that_computes_is_shown_computed() {
fn a_first_part_that_is_cut_short_shows_how_it_begins() {
fn a_form_past_the_cap_is_still_laid_out() {
fn a_form_with_thousands_of_stuck_calls_is_shown_in_good_time() {
fn a_goal_is_computed_where_something_fires() {
fn a_goal_lists_the_projections_that_it_shows() {
fn a_goal_tells_the_test_or_the_shut_call_that_it_waits_for() {
fn a_goal_that_has_no_shape_and_cannot_be_shown_whole_stays_on_one_line() {
fn a_goal_that_is_shown_in_part_reads_the_same_from_the_cache() {
fn a_goal_that_measuring_would_cut_is_read_again_without() {
fn a_goals_stated_and_computed_forms_are_not_left_on_one_wide_line() {
fn a_holes_computed_form_has_more_steps_than_a_normal_form() {
fn a_hypothesis_that_is_printed_again_is_filled_over_lines() {
fn a_later_call_is_shown_where_a_clause_fires_among_its_arguments() {
fn a_long_call_gives_way_to_what_is_much_shorter() {
fn a_long_call_stays_if_the_shorter_form_cannot_be_written() {
fn a_long_call_that_comes_to_a_long_list_gives_way_to_the_call_that_makes_it() {
fn a_long_condition_is_shown_as_far_as_the_steps_reach() {
fn a_long_first_branch_leaves_the_second_in_sight() {
fn a_long_form_is_not_read_whole_beside_a_short_one() {
fn a_long_goal_is_laid_out_by_the_shape_of_its_proofs() {
fn a_look_ahead_gets_beyond_one_long_computation() {
fn a_look_ahead_that_runs_out_of_steps_has_found_nothing() {
fn a_name_that_a_match_defines_is_not_written_at_another_type() {
fn a_name_with_the_mark_in_it_is_no_mark() {
fn a_normal_form_is_shown_under_a_computed_one_that_is_not_whole() {
fn a_normal_form_that_nearly_fills_the_displays_own_steps_is_recorded() {
fn a_normal_form_that_takes_most_of_the_steps_shows_its_calls() {
fn a_part_of_a_tuple_is_shown_by_its_patterns_name() {
fn a_part_that_the_bytes_end_within_carries_a_mark() {
fn a_projection_of_a_call() {
fn a_recursion_that_goes_two_below_shows_its_call_once_a_clause_has_fired() {
fn a_refusal_about_a_records_fields_lists_them_and_shows_a_long_type_computed() {
fn a_refusal_holds_the_call_that_a_type_unfolds_to() {
fn a_refusal_holds_the_wanted_part_of_the_goal_around_it() {
fn a_refusal_shows_its_sides_computed_though_a_stuck_calls_case_is_dear() {
fn a_refusal_that_quotes_a_long_type_shows_it_computed() {
fn a_row_of_short_pieces_fills_its_lines() {
fn a_row_that_is_not_reached(asks: &str) -> String {
fn a_run_of_arrows_inside_a_part_stands_in_the_parts_column() {
fn a_run_of_arrows_stands_in_one_column() {
fn a_searchs_other_long_terms_are_shown_computed() {
fn a_shared_argument_is_computed_where_it_stands() {
fn a_stuck_call_stays_and_its_arguments_are_computed() {
fn a_system_under_two_faces_pastes_back() {
fn a_tactics_refusal_shows_a_long_type_computed() {
fn a_tcoe_before_an_index_that_is_not_written_pastes_back() {
fn a_tcoe_is_not_shown_along_a_let() {
fn a_variable_that_stands_only_in_an_argument_that_is_left_out_is_not_named() {
fn a_whole_display_that_shows_a_variable_out_of_scope_says_so() {
fn a_wide_goal_that_has_no_shape_is_broken_over_lines() {
fn a_wide_hypothesis_is_filled_over_lines() {
fn a_wide_normal_form_value_and_face_are_filled_over_lines() {
fn a_wide_part_is_broken_over_lines_where_there_is_room() {
fn a_wide_part_is_cut_by_its_brackets() {
fn a_wide_record_type_is_broken_between_its_fields() {
fn a_wide_stated_type_is_filled_over_lines_under_the_computed_form() {
fn a_wide_stated_type_is_laid_out_where_the_computing_runs_out() {
fn a_wide_value_of_a_let_is_left_out() {
fn a_written_eliminator_that_is_stuck_opens_no_definition() {
fn an_argument_that_the_call_never_looks_at_is_not_computed() {
fn balanced(lines: &[String]) -> bool {
fn by_shape<'c>(c: &'c Checked, name: &str) -> &'c [String] {
fn check(text: &str) -> Checked {
fn closing_brackets_on_lines_of_their_own_paste_back() {
fn computed_and_its_steps(text: &str) -> (String, u64) {
fn computed_forms_read_back(holes: &str, names: &[(&str, &str, &str)]) {
fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
fn each_broken_line_keeps_what_follows_it() {
fn each_wrong_part_shows_its_long_terms_computed() {
fn goal(c: &Checked, name: &str) -> String {
fn is_whole(c: &Checked, name: &str) -> bool {
fn laid(c: &Checked, name: &str) -> crate::report::ByShape {
fn long_sides_of_a_mismatch_are_shown_computed() {
fn no_argument_is_computed_for_a_call_in_which_nothing_can_wait() {
fn past_a_column_an_arrow_adds_no_margin() {
fn recorded_and_shown_alike(src: &str, tag: &str) -> Seen {
fn rows(rows: &str) -> String {
fn run_once(src: &str, steps: u64, plain: bool) -> Seen {
fn run_over(src: &str, dir: &std::path::Path, steps: Option<u64>, plain: bool) -> Seen {
fn scratch(tag: &str) -> std::path::PathBuf {
fn the_call_of_an_abstract_definition_stays_and_its_body_is_not_asked() {
fn the_conclusion_is_broken_first() {
fn the_functions_own_call_is_in_scope() {
fn the_long_type_beside_two_indices_is_shown_computed() {
fn too_many_lines_are_cut_equally_far_down_each_branch() {
fn tree(deep: usize) -> String {
fn under_a_broken_line_the_stated_type_stands_whole() {
fn under_a_computed_form_that_is_not_whole_the_other_forms_stand_whole() {
fn under_a_lambda_in_an_argument_no_clause_fires_and_a_bare_name_stays() {
fn under_a_lambda_that_states_something_clauses_fire() {
fn what_counts_as_a_clause_that_has_fired() {
fn what_counts_as_stuck() {
fn what_fires_in_an_argument_of_its_own_opens_no_definition() {
fn what_is_laid_out_whole_reads_back() {
fn what_is_passed_on_to_a_hosts_items_is_shown_as_one_mark() {
fn what_the_look_ahead_does_not_reach() {
fn where_nothing_fires_the_normal_form_is_shown() {
from lib.Made.Inner use D
fst p = p.0
fst p = p.0
further : (b : Bool) (s : L ℕ) → when b (Outer s)
further : (n : ℕ) → via n n n n n < n
further b s = ?
further n = ?
g : (P : ℕ → Type 0) (n : ℕ) → P (wf n)
g : (P : ℕ → Type 0) {m : ℕ} (v : Vec ℕ m) → P (fb (vcons zero (vcons zero v)))
g : (x y : ℕ) → pred x ≡ pred y
G = After (Tail (Need at_zero) same) same
G n = (h : Holds (cons n (cons n {list}))) → ℕ
g P n = ?
g P v = ?
g x y = ap pred ?
get (suc n) (A ∷ K) u = get n K u.1
get (suc n) (cons x xs) = get n xs
get (suc n) (cons x xs) = get n xs
get (suc n) (cons x xs) = get n xs
get (suc n) (cons x xs) = get n xs
get (suc n) (cons x xs) = get n xs
get (suc n) (cons x xs) = get n xs
get n [] u = tt
get n nil = nil
get n nil = zero
get n nil = zero
get n nil = zero
get n nil = zero
get n nil = zero
get zero (A ∷ K) u = u.0
get zero (cons x xs) = x
get zero (cons x xs) = x
get zero (cons x xs) = x
get zero (cons x xs) = x
get zero (cons x xs) = x
get zero (cons x xs) = x
goes-in : (q : ℕ × L ℕ) (i : ℕ) → i < len (inner q).1
goes-in q i = ?
goes-on : (i : ℕ) → T (mk i).1
goes-on i = ?
Gone (cons x s) = Holds nil
Gone nil = Holds nil
grown : (f : L ℕ → ℕ) (a : L ℕ) → f (get 1 (cons a (cons (onto 64 nil) nil))) ≡ 0
grown f a = ?
h : (c : {deep}) → Holds (c{}).here
h : (s : L ℕ) → (t : L ℕ) → Both s
h : (s : L ℕ) → Arrows {}zero{} s
h : (s : L ℕ) → Chain {}zero{} s
h : (s : L ℕ) → Deep {}zero{} s
h : (s : L ℕ) → ltb (suc zero) (suc (len s)) ≡ true
h : ({s} : L ℕ) → Chain {}zero{} {s} × (ℕ → Chain (suc zero) {s})
h = ?
h = ?
h = ?
h = ?
h c = ?
h s = ?
h {s} = ?
held : (b : Bool) (s : L ℕ) → when b (Held (len (cons zero s)))
held b s = ?
Held x = hold x ≡ zero
here : (A C : Type 0) (K : Either A C → Type 0) (e : Either A C) → K (kept A C true e)
here A C K (inl a) = ?
here A C K e = ?
hidden : (c : Out) → W c
hidden : (f : L (L ℕ) → ℕ) → f (pair 8) ≡ 0
hidden : Mag → Mag
hidden : Mine → Bool
hidden : ℕ × L ℕ → ℕ → ℕ × L ℕ
hidden : ℕ × ℕ → ℕ → ℕ
hidden = λ (a, c). let f : a ≡ c → ℕ = λ _. c in λ a. f _
hidden c = ?
hidden f = ?
hidden m = m
hidden q v = (v , q.1)
hidden x = x
hold x = x
Hold X k = k ≡ k
hundred = times (ten zero) (ten zero)
impl Seen {
implicit : (p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → L (Wide p)
implicit p = ?
In K n idx h u = idx u < len (h (get n K u))
Index {n = n} p a b c d = P n
infix 4 ◌<◌
infix 4 ◌≡◌
infixr 1 ◌⊎◌
infixr 5 ◌∷◌
inner q = (pair q).1
Inner s = len (cons zero s) ≡ zero
inside : Seq 0 code
inside = step 0 (λ i. 0) (step 1 (λ i. 0) (step 2 (λ i. 2) done))
is : (s : L ℕ) → Is far s
Is k s = zero ≡ len (walk k s)
is s = ?
ite false a b = b
ite true a b = a
itself : (b : Bool) (s : L ℕ) → when b (empty (cons zero s))
itself b s = ?
itself G g = g
join : ℕ → L ℕ → L ℕ → L ℕ
join k s t = s
joins k = record { on = join k nil'; Ty = ℕ }
k : (b : Bool) (s : L ℕ) → twice b (λ s'. wp prog s' (λ s''. len s'' ≡ len s)) s
k : (s : L ℕ) → Long s
k : Holds {}
k : {a : ℕ} → pred a ≡ pred a → (ℕ → a ≡ a) → ℕ
k = ?
k = ?
k b s = ?
k p f = 0
Keep x k = k ≡ k
kept : (a b : ℕ) → Two a b → ℕ × Two a b
kept : (K : Ts) (n : ℕ) (idx : Tys K → ℕ) (h : nth n K → L ℕ) (u : Tys K) → In K n idx h u
kept a b r = (nil, record r {{ n = 0 }})
kept A C false e = e
kept A C true e = e
kept K n idx h u = ?
l : (s : L ℕ) → Long s
l : Computes (many (times (ten zero) (times (ten zero) (times (ten zero) (ten zero)))))
l = ?
l = ?
L ℕ →
label : (c : Out) → record {c : Out; y : At c.inner} × (c.n ≡ zero)
label c = ?
Last m s = m ≡ zero
late : (p : ℕ × ℕ) → p.1 ≡ 3 → ℕ
late = λ (m, k) e. both (λ i. pred m) e
later : (k : ℕ) → ℕ
later k = let f : (P : Holds _ → Type 0) (h : Holds _) → P h = λ P h. ? in let r = f (λ _. ℕ) (holds {list}) in k
left : (f : ℕ → ℕ) (a b : ℕ) → f a ≡ b → f (get 0 {long}) ≡ f (get 1 {long})
left : (n : ℕ) (s : L ℕ) → len (cons zero s) ≡ uses n true
left : (n : ℕ) → {}
left f a b h = rw h
left n = ?
left n s = ?
len (cons x xs) = suc (len xs)
len nil = zero
less x y = (x , x < y)
listed : Unit {0} → Many
listed x = x
lit : {{m n : ℕ}} → Fits (get m (cons n nil)) → Lt m n
lit e = ?
literal : (r : R) → Box (Literal r.a r.a r.a r.a r.a r.a r.a r.a)
Literal a b c d e f g h = On (record { a = a; b = a })
literal r = ?
long : (a b : ℕ) → get 0 {table} ≡ get 1 {table}
long : (b : Bool) (s : L ℕ) → made b (λ n. wp (twice (twice (twice (twice (load n))))) s (λ t. len t ≡ n) × (n ≡ n))
long : (p : ℕ × ℕ) → All p.0 p.1 p.1 p.0
long a b = search
long a b c d = record { on = second a b c d; Ty = ℕ }
long b s = ?
long p = ?
Long s = (a…b < len s) × (suc a…b < len s) × (suc (suc a…b) < len s) × (suc (suc (suc a…b)) < len s) × (suc (suc (suc (suc a…b))) < len s)
Long s = (base < len s) × (suc base < len s) × (suc (suc base) < len s) × (suc (suc (suc base)) < len s) × (suc (suc (suc (suc base))) < len s) × (suc (suc (suc (suc (suc base)))) < len s) × (suc (suc (suc (suc (suc (suc base))))) < len s)
Long s = (len s ≡ len s) × Holds {}
longer : (a b : ℕ) → get 0 {longer} ≡ get 1 {another}
longer : (s t : L ℕ) → Longer s t
longer a b = search
longer s t = ?
Longer s t = len t < len (cons zero s)
ltb (suc n) (suc m) = ltb n m
ltb n zero = false
ltb zero (suc m) = true
m : (s : L ℕ) → Many s
m : (s : L ℕ) → Named s
m = ?
m = ?
made : (b : Bool) (m : ℕ) (s : L ℕ) → when b (First (pair (len (cons zero s)) m))
made : (q : ℕ × L ℕ) (v i : ℕ) → i < len (upd q v).1
made : ℕ → Carried
made a b c d e f = record { a = a; b = a }
made b m s = ?
made false P = ⊥
made m = record { mul = λ a b. suc (m.mul b a) }
made n = record { carrier = ℕ }
made q v i = ?
made true P = P zero
makes : (r : R) → On (made r.a r.a r.a r.a r.a r.a)
makes r = ?
makes s = (len (cons zero s) , zero)
makes s = made (len (cons zero s))
many (suc n) = seq (load zero) (many n)
Many (suc n) k = (k ≡ n) × Many n k
Many (suc n) s = Is (far s) × Many n s
Many (suc n) x = (x ≡ x) × Many n x
many : Mine → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
Many = L Mine
Many s = {}Holds s
many x = (x, x, x, x, x, x, x, x, x, x)
many zero = skip
Many zero k = ⊥
Many zero s = ⊥
Many zero x = ⊥
matched : Pick (not false) → ℕ
matched x = x.now
mid : (q : ℕ × L ℕ) (i : ℕ) → i < (pick q).1
mid q i = ?
Mid s = Last (len (cons zero s)) s
middle : (b : Bool) (s : L ℕ) → when b (Mid s)
middle b s = ?
Mine = Res sig
mk i = (i , ltb i (suc (suc zero)))
mod _ (a : ℕ) (one : One {table}) (two : Two {table}) where
mod _ (a b : ℕ) (r : Both {table}) where
mod _ (A B C : Type 0) where\n  pub Pre : Type 0\n  Pre = A\n
mod _ (A B C D : Type 0) where
mod _ (a b c d : ℕ) where
mod _ (b : Bool) (A : Type 0) where
mod _ (k : ℕ) where
mod _ (k : ℕ) where
mod _ (k : ℕ) where
model a b c d = record { now = table; then = a }
more (cons x xs) = cons x (cons x xs)
More n s = Same n (len (cons zero s))
more n s = same n (len (cons zero s))
more nil = nil
mul (suc n) m = add m (mul n m)
mul (suc n) m = add m (mul n m)
mul zero m = zero
mul zero m = zero
mutual
n : (b : Bool) → runs b prog × runs true prog
n : (s : L ℕ) → Dep (cons zero s)
n : Holds {}
n = ?
n = ?
n b = ?
N X n = record
name : (r : R) → Box (Name r.a r.a r.a r.a)
Name a b c d = Own a
name r = ?
Named (cons x s) = Holds s
named : (p : ℕ × L ℕ) (i : ℕ) → i < len (snd (get (suc zero) (ℕ ∷ (ℕ × L ℕ) ∷ []) (i , (p , tt))))
named : {n : N} (p : P n) (r : R) → Box (Index p r.a r.a r.a r.a)
Named a b g c d = g.pre c d
Named nil = zero < zero
named p i = ?
Named s = (p : L (L (zero < len {nest}))) × Kept (L ℕ) s × Kept (L (L (zero < len s))) nil × Kept (L (L (zero < len {nest}))) p
named {n = n} p r = ?
nat = record { Ty = ℕ }
near : Down 8 → ℕ
near x = x
Need {{n}} _ = ℕ × r.F (cons n ({list}))
neither : (w n : ℕ) → Fits w n
neither w n = ?
Nest s = (zero < len s) × ((suc zero < len s) × ((suc (suc zero) < len s) × ((suc (suc (suc zero)) < len s) × (len s ≡ len s))))
nested n = ?
nil' : L ℕ
nil' = nil
none : (c : Out) → ℕ
none : (p : ℕ × ℕ) → {}
none : record {{}}
none = (zero , zero)
none c = ?
none f n = zero
none n = zero
none p = ?
not false = true
not true = false
Nothing n = Unit {0}
nth (suc n) (A ∷ K) = nth n K
nth n [] = Unit {0}
nth zero (A ∷ K) = A
numeral : (n : ℕ) → first n 40 < n
numeral n = ?
odd (suc n) false = odd n true
odd (suc n) true = odd n false
odd zero b = b
of_an_instance : (n : ℕ) ⦃r : Both n⦄ → ℕ
of_an_instance n ⦃r⦄ = ?
on s = s.row
One (cons x xs) = x < suc x
One m s = len s ≡ m
One nil = Unit {{0}}
onto (suc n) xs = onto n (cons n xs)
onto zero xs = xs
open plain ℕ use on as upon
ops k = record { ◌∗◌ = join k; size = len; ◌⊨◌ = λ (s : L ℕ) n. P s n; Word = L ℕ; ◌≈◌ = ◌≡◌ }
other A B C b (inl a) = inl b
other A B C b (inr c) = inr c
Outer s = Hold (Inner s) zero
outside : (k : ℕ) (s : L ℕ) → P ((ops k).◌∗◌ s s) zero
outside : ℕ
outside = nil
outside k s = ?
over_it_outside : (k : ℕ) (s : L ℕ) → P (twice k s) zero
over_it_outside k s = ?
own : (s : L ℕ) (b : Bool) → when b (Same (len (cons zero s)) (len s))
Own n = P n × P n × P n
own s b = ?
p : (b : Bool) (n m : ℕ) → when b (P (n , m))
p : (b : Bool) (s : L ℕ) → made b (λ n. T (not true) × (n ≡ n))
p : (c : Deep {}zero{}) → Pick {}nil{} (when true (Holds (c{}).here))
p : (k : ℕ) → L (Drops k k k k (Many (times hundred (ten zero)) k))
p : (k : ℕ) → Many hundred (down (times hundred hundred) k)
p : (m : Mag) (a b : ℕ) (s : L ℕ) → (stands m).mul a b ≡ len (cons zero s)
p : (P : ℕ → Type 0) (k : ℕ) → P (add (cnt 10 k) (cnt 10 (suc k)))
p : (s : L ℕ) → Many 160 s
p : (s : L ℕ) → With (λ x. len (cons x nil) ≡ x) × Row s 4
p : G
p = ?
p b n m = ?
p b s = ?
p c = ?
p k = ?
p k = ?
p m a b s = ?
P p = (elim (fst p) [ zero ↦ true | suc k ↦ false ]) ≡ true
p P k = ?
p s = ?
p s = ?
pair (suc n) = cons (go 64) nil
pair (suc n) = cons (go n) nil
pair : (x y : ℕ) → pick zero (x , y) ≡ y
pair a c = (a , c)
Pair n = Both
pair q = (zero , q)
Pair s = (len (cons zero s) ≡ len s) × ℕ
pair x y = ?
pair zero = nil
pair zero = nil
part : (a b : ℕ) → (get 0 {long} ≡ a) × (get 0 {long} ≡ get 1 {long})
part : (b : Bool) (m : ℕ) (s : L ℕ) → when b (First (len (cons zero s) , m))
part a b = search
part b m s = ?
part-repeats : (a b : ℕ) → (a ≡ a) × (get 0 {longer} ≡ get 1 {longer})
part-repeats a b = search
passed : Up → ℕ
passed x = x
path : (b : Bool) (i : 𝕀) → when b (At (λ j. zero) i)
path b i = ?
pick (suc k) n = (k, k, k)
pick (suc n) (a , b) = b
pick (suc n) k A = record { on = join k nil; Ty = A }
pick : ℕ → ℕ → ℕ
pick a (suc k) = k
pick a zero = shut a
Pick false = ℕ
pick q = (zero , (same q).0)
Pick s X = X
Pick s X = X
Pick true = Mine
pick zero (a , b) = a
pick zero k A = record { on = cons k; Ty = A }
pick zero n = (n, n, n)
picked : (g : Fn) (n : ℕ) → Asked g (pick zero n)
picked g n = ?
plain A = record { on = same; Ty = A }
plain r = record { row = r }
plus (suc j) k = suc (plus j k)
plus (suc j) k = suc (plus j k)
plus (suc j) k = suc (plus j k)
plus zero k = k
plus zero k = k
plus zero k = k
pred (suc n) = n
pred (suc n) = n
pred zero = zero
pred zero = zero
premise : (f : ℕ → ℕ) (a b : ℕ) → (get 0 {long} ≡ get 1 {long} → f a ≡ b) → f (f a) ≡ a
premise f a b e = search e
printed : (n : ℕ) → L (Told n n n n)
printed n = ?
product : (b : Bool) (s : L ℕ) → when b (Pair s)
product : (on (plain (record { Ty = ℕ × ℕ }))).Ty → ℕ
product b s = ?
product x = x.now
prog = seq (load zero) skip
projected : (b : Bool) (n m : ℕ) → when b (First (n , m))
projected : (b : Bool) (s : L ℕ) → when b (makes s).carrier
projected : (g : Fn) (n m k : ℕ) → Asked g (n, m, k)
projected b n m = ?
projected b s = ?
projected g n m k = ?
pub At : E × E → E → Dec E → Type 0\nAt a b c = ⊥\n\npub On : E × E → E → E → Type 0\nOn a b c = ⊥\n
pub data Box (A : Type 0) : Type 0 where
pub data E : Type 0 where\n  none : E\n  more : E → E\n  other : E\n
pub data N : Type 0 where
pub data N : Type 0 where\n  z : N\n  s : N → N\n
pub data On : R → Type 0 where
pub data P : N → Type 0 where
pub Num : E → E → N → Type 0\nNum a b c = ⊥\n
pub record R : Type 0 where
pub Two : Type 0 → Type 0 → Type 0\nTwo A B = A\n\npub K : Type 0\nK = ⊥\n
put (suc n) (A ∷ K) x u = (u.0 , put n K x u.1)
put n [] x u = tt
put zero (A ∷ K) x u = (x , u.1)
q : (m : Mag) (a b : ℕ) → (made m).mul a b ≡ zero
q : (s : L ℕ) → Rel (cons zero s)
q : (s : L ℕ) → Rel (cons zero s)
q : (s : L ℕ) → Rel (cons zero s)
q m a b = ?
q s = ?
q s = ?
q s = ?
r : (s : L ℕ) → Small (cons zero s)
r : Gone {}
r : Row (times (ten zero) (ten zero))
r : Row (λ n. n) ({rows})
r = ?
r = ?
r = ?h
r = record {{ F = λ xs. Bool }}
r s = ?
r' : ARowUnderANameThatIsLongEnoughToHaveTheGoalLaidOutInLinesAndNotOnOneLineOfAHundredAndSixtyBytes
r' = ?
reach : (r : R) → Box (Reach r.a r.a r.a r.a r.a r.a r.a r.a r.a r.a)
Reach a b c d e f g h i j = D
reach r = ?
record Args : Type 0 where
record Both (n : ℕ) : Type 0 where
record Boxed : Type 0 where
record Call : Type 0 where
record Carried : Type 1 where
record Fn : Type 1 where
record One : Type 1 where
record Ops : Type 1 where
record Out : Type 0 where
record Sig : Type 1 where
record Slot : Type 1 where
record Two (a b : ℕ) : Type 0 where
ref s = plain (record { Ty = L s.row.Ty })
refused : (p : ℕ × ℕ × ℕ) (k : ℕ) → Within (λ u. u.1) k (p.2, p.0, p.1)
refused p k = assumption
Rel (cons x s) = Holds {}
Rel (cons x s) = zero < len {}
Rel (cons x s) = zero < len {}
Rel nil = zero < zero
Rel nil = zero < zero
Rel nil = zero < zero
rep (suc n) x = cons x (rep n x)
rep (suc n) x = cons x (rep n x)
rep zero x = nil
rep zero x = nil
repeats : (a b : ℕ) → get 0 {longer} ≡ get 1 {longer}
repeats a b = search
Res s = (on s.result).Ty
rest (cons c cs) = cs
rest nil = nil
Row (suc n) = T (even (times (suc n) (times (ten zero) (ten (ten zero))))) × Row n
row : (f : L ℕ → ℕ) (a b : L ℕ) → f (get 2 (cons a (cons b (cons (rep 64 0) nil)))) ≡ 0
Row f (suc n) = T (odd (times (suc n) (ten (ten (none f n)))) true) × Row (λ x. f x) n
row f a b = ?
Row f zero = ⊥
Row s (suc n) = Asked s (even (times (suc n) (times (ten zero) (ten (ten (none n)))))) × Row s n
Row s zero = ⊥
Row zero = ⊥
runs false c = ⊥
runs true c = Unit {0}
same : L ℕ → L ℕ
Same A B = (i : 𝕀) → Type 0 [ i = 0 ↦ A | i = 1 ↦ B ]
same a b = a
Same a b = a ≡ b
Same a b = a ≡ b
same n = n
same q = q
Same s = s
same s = s
same {{A}} = λ i. A
sealed : ToShut → ℕ
sealed n s = ?
sealed x = x
second (suc k) x y = x
second : (b : Bool) (s : L ℕ) → when b (Second s)
second a b c d = b
second a b c d s = cons d s
second b s = ?
Second s = One zero (cons zero s)
second zero x y = y
short : (a b : ℕ) → get 0 (cons a nil) ≡ b
short : (f : L ℕ → ℕ) → f (zeros 64) ≡ len (zeros 64)
short : (p : ℕ × ℕ) → first p.0 p.1 < p.1
short a b = search
short f = ?
Short i = len i.l ≡ i.a
short p = ?
shown : (r : R) → Box (Shown r r.a r.a r.a r.a)
shown r = ?
Shown r a b c d = P r.a
shows-it : (a b : ℕ) → suc a ≡ b → get 1 (cons (suc a) {table}) ≡ get 1 {table}
shows-it a b h = rw h
Shut : Type 0
shut : ℕ → ℕ
Shut = ℕ
shut n = n
shut n = n
sig = record { result = ref (plain nat) }
Small (cons x s) = zero < len {}
Small n = zero < n
Small nil = zero < zero
snd p = p.1
stands m = hidden m
stands-for : (x y : ℕ) → (less x y).1
stands-for x y = ?
stated : (c : Out) → At c.inner × (c.inner.a ≡ c.inner.a)
stated : (on (plain nat)).Ty → Bool
stated c = ?
stated x = x
step : {n : ℕ} {c : L Cmd} (k : ℕ) → k ≡ n → Seq (suc n) (rest c) → Seq n c
step {n = n} k e s = record { holds = λ i. n }
struct Seen {
stuck (suc a) b c d = c
stuck : (a b n : ℕ) → get n {table} ≡ get (suc n) {table}
stuck : (b : Bool) → Pick b → ℕ
stuck : (c : Bool) (p : ℕ × L ℕ) (i : ℕ) → i < len (either c p).1
stuck : (n : ℕ) (p : ℕ × ℕ) → pick n p ≡ zero
stuck a b n = search
stuck b x = x
stuck c p i = ?
stuck n p = ?
stuck zero b c d = b
t : (a b : ℕ) → (get 1 {table} ≡ a) × ℕ → ℕ
t : (a b : ℕ) → Id ℕ (get 0 {table}) (get 1 {table})
t : (a b c : ℕ) → get 0 {table} ≡ a → get 1 {table} ≡ a → (get 1 {table} ≡ a) × ((get 0 {table} ≡ a) × ℕ) × (get 0 {table} ≡ c)
t : (P : ℕ → Type 0) (c : ℕ × ((ℕ → ℕ) × ℕ)) → P (after (cons (down c).0 nil) c.0)
t : (s : L ℕ) → Named (cons zero {})
t a b = Prim.refl
t a b c h k = (h, (k, nil), search)
t a b h = use-it (get 0 {table}) _ h
T false = ⊥
t P c = ?
t s = ?
T true = Unit {0}
table = rep 64 1
Tail {{B = B}} N _ = L B × L B
taken : (f : ℕ → ℕ) (a b : ℕ) → ((n : ℕ) → f n ≡ n) → f (get 0 {long}) ≡ b
taken f a b lem = cc (lem _)
ten n = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc n)))))))))
ten n = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc n)))))))))
ten n = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc n)))))))))
term : (n : ℕ) (s : L ℕ) → more n s ≡ n
term : (p : ℕ × ℕ × ℕ) (k : ℕ) → second p.2 p.0 p.1 p.1 < k
term n s = ?
term p k = ?
three (cons x xs) a b = b
three nil a b = a
Three s = (zero < len {t}) → (zero < len {t}) → (zero < len {t})
through : (b : Bool) (m : ℕ) (s : L ℕ) → when b (Through (len (cons zero s) , m))
through b m s = ?
Through p = fst p ≡ zero
times (suc n) m = plus m (times n m)
times (suc n) m = plus m (times n m)
times (suc n) m = plus' m (times n m)
times zero m = zero
times zero m = zero
times zero m = zero
Told a b c d = Is {A = ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℕ} (λ x. a)
ToShut = Shut
tuple : (x y : ℕ) → T (z (x , y))
tuple x y = ?
twice (suc n) = suc (suc (twice n))
twice (suc n) = suc (suc (twice n))
twice : (c : Call) (i : ℕ) → i < len (get (suc zero) (ℕ ∷ (ℕ × (ℕ × L ℕ)) ∷ []) (i , (c.args.d , tt))).1.1
twice : ℕ
twice = let t : G _ = λ h. ? in zero
twice c = seq c c
twice c i = ?
Twice f n = f n ≡ f (suc n)
twice false K s = K (cons zero s)
twice true K s = K s
twice zero = zero
twice zero = zero
Two (cons x xs) = (x ≡ x) × ((x ≡ x) × (x < suc x))
two : Mine → ToShut → ℕ × ℕ
two : Seq 0 code × Seq 1 (rest code)
two = (done, done)
two n = ?
Two nil = Unit {{0}}
Two s = (zero < len {}) → (zero < len {})
two x y = (x, y)
type : (n : ℕ) (s : L ℕ) → More n s
type : (p : ℕ × ℕ × ℕ) (k : ℕ) → Within (λ u. u.1) k (p.2, p.0, p.1)
type n s = ?
type p k = ?
Tys (A ∷ K) = A × Tys K
Tys [] = Unit {0}
u : (a b : ℕ) → P (get 0 {table}) b
u : (a b a-rather-long-name-for-a-number-that-stands-twice-in-a-type : ℕ) → P a-rather-long-name-for-a-number-that-stands-twice-in-a-type a-rather-long-name-for-a-number-that-stands-twice-in-a-type (get 1 {table}) → P a-rather-long-name-for-a-number-that-stands-twice-in-a-type a-rather-long-name-for-a-number-that-stands-twice-in-a-type (get 0 {table})
u : (n : ℕ) → Nothing n × Pair n × T (ltb n zero) × when (ltb n (suc zero)) (Nothing n)
u : (P : ℕ → Type 0) (c : ℕ × ℕ) → P (f (λ y. c.1) c.0)
u : (s : L ℕ) → Holds (Same {})
u : (X : Type 0) (n : ℕ) → N X n
u a b = p
u a b a-rather-long-name-for-a-number-that-stands-twice-in-a-type h = h
u n = ?
u P c = ?
u s = ?
u t = ?
u X n = ?
under : (x : ℕ) → pred x ≡ pred x → ℕ
under x p = k p (λ x. ?)
unfolded : (c : Out) → Short c.inner
unfolded c = ?
unfolding dbl
unfolding dbl
unfolding empty
unfolding fa
unfolding pick
unfolds : (b : Bool) (s : L ℕ) → when b (empty (cons zero s))
unfolds b s = ?
unless b = when b ℕ
unnamed : (n : ℕ) (f : ℕ → ℕ) (a b : ℕ) → (get 0 (cons (f a) {long}) ≡ get 2 (cons (f a) {long}) → f a ≡ b) → get 1 (cons n (cons (f a) {long})) ≡ get 3 (cons n (cons (f a) {long}))
unnamed : (V : ℕ → Type 0) (f : (n : ℕ) → V n → ℕ) (p : (n : ℕ) × V n) (k : ℕ) → k ≡ 3 → ℕ
unnamed : {n : N} (p : P n) (r : R) → Box (Index p r.a r.a r.a r.a)
unnamed _ f a b e = search e
unnamed p r = ?
unnamed V f = λ (_, v) k e. both (λ i. pred (f _ v)) e
upd q v = (v , q.1)
use crate::session::{
use-it : {{A : Type 0}} (x y : A) → x ≡ y → ℕ
use-it x y e = zero
uses n false = n
uses n true = dbl n
v : (a b : ℕ) → Q {{0}} (get 0 {table}) → Q {{1}} (get 0 {table})
v : {A : Type 0} (f : A → A) (n : ℕ) → Behind n × Dom f × T true
v : {{s : L ℕ}} → Tag s → Long s
v a b h = h
v f n = ?
v {{s = s}} t = ?
variable : (p : ℕ × ℕ) → pick (suc zero) p ≡ zero
variable p = ?
via a b c d e = first a b
w : (k : ℕ) (h : Holds {0}) (u : Holds {0}) → Of nil (holds nil) → Of _ h
w : (s : L ℕ) → {} → Holds s
w : {{n : ℕ}} (a b : ℕ) → V n → second 0 n (get 1 {table}) ≡ a → second 0 n (get 0 {table}) ≡ a
w = ?
w a b v h = h
w k h u o = ?
W o = record {c : Out; y : o.n ≡ zero; w : At c.inner}
W Q s = {wide}
w s = ?
waited : (a b : ℕ) → get 0 {table} ≡ a → Lt 0 1 × (get 1 {table} ≡ a)
waited : Seq 0 code
waited = step 0 (λ i. 0) done
waited a b h = (lit fits, h)
waits : (c : Out) → ℕ
waits : (p : ℕ × ℕ) → pred p.0 ≡ pred p.1
waits = λ (m, k). ap pred ?
waits c = let x : c.n ≡ ? = ? in zero
walk (suc n) s = walk n s
walk zero s = s
wf n = J ℕ n (λ y _. ℕ) (elim n [ zero ↦ zero | suc k ↦ k ]) n Prim.refl
when false X = ⊥
when true X = X
whole : (g : Fn) (n m : ℕ) → Named n n g n m
whole g n m = ?
Wide a = ⊥ × ⊥
Wide s = (len s ≡ len s) × (Holds {} → Holds {} → (zero < len s) × (len s ≡ len s))
Wide s = (zero < len {nest}) × (len s ≡ len s)
Wide s = (zero < len {}) × (len s ≡ len s)
with_no_block : (s : L ℕ) → P (upon s) zero
with_no_block s = ?
within : (b : Bool) (s : L ℕ) → when b (First (makes s))
within : Seq 0 (cons (seq skip (load 1)) nil)
within = done
Within at k u = at u < k
within b s = ?
within i l = i < len l
Within K n idx h u = within (idx u) (h (get n K u))
wp (guard i) s Q = when (ltb i (suc (suc zero))) (Q s)
wp (load i) s Q = (i < len s) × Q (cons i s)
wp (seq a b) s Q = wp a s (λ s'. wp b s' Q)
wp (test i a b) s Q = branch (ltb i (len s)) (wp a s Q) (wp b s Q)
wp skip s Q = Q s
wrap p = (get zero ((ℕ × L ℕ) ∷ []) (p , tt) , zero)
written : (s : L ℕ) → T (ltb (suc zero) (suc (len s)))
written s = ?
x : (a b : ℕ) → get 1 {table} ≡ a → ℕ
x a b h = use-it (second 0 _ (get 0 {table})) a h
y : {{t : L ℕ}} → Both {0}t{1} (even (mul 900 900))
y = ?
z (suc n , m) = false
z (zero , m) = true
z : (s : L ℕ) → Both {0}s{1} (even (mul 900 900))
z s = ?
zeros n = rep n 0
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
