







































































































































                        t : Q.Nat.Two → Q.Nat.Two\nt b = unfold same in (same b)\n";
                    "lib.Algebra.Nat",
                    "pub data Two : Type 0 where\n  ff tt : Two\n",
                !types.iter().any(|ty| ty.contains(&bare)),
                "{first}: {types:?}"
                "{pre}t : (n : ℕ) → {of}\nunfolding {line}\nt n = {body}\n"
                (
                ("lib.Algebra", "pub mod Nat\n"),
                ),
                ..CheckOptions::on(stack)
                .collect();
                .map(|a| (a.ty.to_string(), a.body.to_string()))
                1 => "a".to_string(),
                _ => format!("z{}", i - 1),
                cache: Some(crate::session::Cache { dir, threads: 0 }),
                for_a_report,
             both : {{k : ℕ}} → D k → D k → ℕ\nboth d e = zero\n\n\
             g : {{k : ℕ}} → D k → D (unfold ◌+◌ in let a : ℕ = k in a + a)\ng d = mk _\n\n\
             t : ℕ → ℕ\nt n = {body}\n"
            !ty.contains("lib.Algebra") && !body.contains("lib.Algebra"),
            "(let f : ℕ → ℕ = unfold ◌+◌ in λ k. n + k in D (f n))",
            "(let p : ℕ × ℕ = unfold ◌+◌ in (n + n, n) in D p.0)",
            "(w : W) → Q (elim w as (λ x. Tw) [ mk {binder} b ↦ b ]) → Tw"
            "D (n + n)",
            "D (n + n)",
            "D (suc (double (0 + n)))",
            "D (w (twice (suc n)))  (computed: D (w (suc (suc (twice n)))))",
            "D (w (twice (suc n)))",
            "HOLE",
            "HOLE",
            "let (a, b) : ℕ × ℕ = (n, FORM) in later (mk b) e",
            "let g : ℕ → ℕ = λ n. FORM in let y : (j : ℕ) → D (g j) = _ in n",
            "let w : ℕ = FORM in later (mk w) e",
            "let w : ℕ = FORM in let f : D w → ℕ = λ d. elim d [ mk zero ↦ n ] in n",
            "let w : ℕ = FORM in let y : ℕ = _ in let d : D (pr y) = mk w in n",
            "let w : ℕ = suc (FORM) in let y : ℕ = _ in let z : suc y ≡ w = refl in let x : D y = mk n in n",
            "let y : ℕ = _ in let x : D y = ? in let z : y ≡ suc w = refl in n",
            "nest n (HOLE)",
            "r : ℕ → ℕ\nr zero = zero\nr (suc n) = h (r n)\n  where\n    h : ℕ → ℕ\n    h x = unfold ◌+◌ in (zero + x)\n"
            "the value `w`",
            "type `(j : ℕ) → D (g j)`",
            "type `D y`",
            "w : Type 0 = unfold ◌+◌ in D (zero + zero)",
            "w : ℕ → ℕ = λ n. FORM",
            "w → D n",
            "w → D n",
            "w`: does not hold",
            "y ≔ suc w : ℕ",
            "yea".to_string(),
            "{body}"
            "{cold:?}"
            "{c}c-is : (k : ℕ) → c (suc k) ≡ k\nunfolding c ◌+◌\nc-is k = refl\n"
            "{dord}is : dord (mk zero) (suc (suc zero)) ≡ suc zero\nunfolding dord ◌+◌\nis = refl\n"
            "{dord}not : dord (mk (suc zero)) (suc zero) ≡ zero\nunfolding dord ◌+◌\nnot = refl\n"
            "{f}t : ℕ\nt = f {k} (unfold ◌+◌ in refl) (unfold double in zero) (mk zero)\n"
            "{name}: {:?}",
            "{one}is : one ≡ suc zero\nunfolding one ◌+◌\nis = refl\n"
            "{PRE}lem : (n : ℕ) → D (unfold ◌+◌ in {of}) × D (unfold ◌+◌ in zero + n) → ℕ\nlem n d = zero\n\n\
            "{pre}t : (n k : ℕ) → k ≡ n → ℕ\nt n k e = {body}\n"
            "{PRE}{}{to}sw : ℕ → ℕ → ℕ\nsw zero b = b\nsw (suc a) b = {body}\n",
            "{refused:?}"
            "ℕ",
            "≟ `b`",
            "≟ `w`",
            "◌+◌ double",
            "◌+◌",
            "◌+◌",
            (c.decls.into_iter().find(|d| d.name == "t")).expect("reported")
            (c.decls.into_iter().find(|d| d.name == "t")).expect("reported")
            (d.name.clone(), words.unwrap_or_default())
            (d.status, d.errors.len(), d.goals.len()),
            (Status::HasHoles, 0, 1),
            (t.reused, lines)
            ));
            );
            ..CheckOptions::on(stack)
            ..CheckOptions::on(stack)
            ..CheckOptions::on(stack)
            ..CheckOptions::on(stack)
            ..CheckOptions::on(stack)
            .as_ref()
            .decls
            .expect("a let")
            .expect("reported")
            .expect("reported")
            .expect("reported")
            .filter(|n| format!("{n:?}").contains("on this `unfold … in` the name does nothing"));
            .find(|d| d.name == "r")
            .find(|d| d.name == n)
            .find(|d| d.name == name)
            .glued
            .goals
            .iter()
            .iter()
            .iter()
            .iter()
            .notes;
            .status
            .value
            // (the form has several constants: one of them is closed over the context, and so holds the `elim`)
            2,
            ];
            allow_holes: true,
            allow_holes: true,
            allow_holes: true,
            assert!(
            assert!(took < 100_000, "{took}");
            assert!(types.contains(&primed), "{first}: {types:?}");
            assert_eq!(refused(&c), []);
            assert_eq!(t("_").obligations[0].decided_by[0].slot_type.glued, shown);
            cache: cache.map(|dir| crate::session::Cache { dir, threads: 0 }),
            check_file(&text, stack)
            crate::session::MemoryModules([("lib.Low".to_string(), low)].into_iter().collect());
            crate::session::Verdict::RejectedElaboratorBug
            d.errors
            for_a_report: true,
            format!("let z{i} : Pr = sep {half} {half} in ")
            format!("let {word} : Tw = yea in {word}"),
            holds,
            holds,
            holds,
            holds,
            let (_, types) = lines_of_a_case(word, leaf, &first, None);
            let _lies = super::TheDoorLies::in_forms();
            let bare = format!("mk {word} b");
            let body = body.replace("HOLE", hole);
            let c = check_file(&text, stack);
            let c = crate::session::check_with(text, "lib.App", &mut resolve, options);
            let c = run(&format!(
            let files = [
            let files = files.map(|(name, text)| (name.to_string(), text.to_string()));
            let half = match i {
            let lines: Vec<(String, String)> = (t.auxiliary.iter())
            let mut resolve = crate::session::MemoryModules(files.into_iter().collect());
            let options = CheckOptions {
            let primed = format!("(w : W) → Q (elim w as (λ x. Tw) [ mk {word}' b ↦ b ]) → Tw");
            let t = c.decls.iter().find(|d| d.name == "t").expect("reported");
            let text = "use lib.Algebra as Q\n\nsame : Q.Nat.Two → Q.Nat.Two\nsame b = b\n\n\
            let took = crate::session::COMPUTED_FORMS_TOOK.get();
            let words = d.errors.first().map(|e| e.message.finding());
            matches!(&refused[..], [(n, w)] if n == "sw" && w.contains("second")),
            record_info: true,
            spoiled.verdict(),
            super::clauses_checked::stated(text.clone(), "sw").len(),
            super::HONEST_AND_LIAR
            t.auxiliary.iter().map(|a| a.ty.to_string()).collect(),
            t.reused,
            };
            };
         a : ℕ → ℕ\na n = lem n ?\n\nb : ℕ → ℕ\nb n = let h = lem n in ?\n\nc : ℕ → ℕ\nc n = ?\n",
         a-type : T\na-type = λ d. zero\n\n\
         abbrev p : (n : ℕ) → zero + n ≡ n\np n = λ i. unfold ◌+◌ in n\n\n\
         abbrev T : Type 0\nT = unfold ◌+◌ in (D (zero + zero) → ℕ)\n\n\
         apart : ℕ → ℕ\napart n = let w : ℕ = unfold ◌+◌ in (zero + n) in let x : D w = mk w in x\n\n\
         call : (k : ℕ) → c (suc k) ≡ k\nunfolding c\ncall k = refl\n\n\
         ends : (n : ℕ) → (i : 𝕀) → D (p n i) → D n\nends n i d = d\n\n\
         field : ℕ → ℕ\nfield n = let w : ℕ × ℕ = (n, unfold ◌+◌ in (zero + n)) in let x : D w.1 = mk w.0 in n\n\n\
         held : ℕ → ℕ\nheld n = let w : ℕ = unfold ◌+◌ in (zero + n) in let x : w ≡ n = refl in n\n\n\
         lem : (n : ℕ) → D (unfold ◌+◌ in (zero + n)) → ℕ\nlem n d = zero\n\n\
         no-path : (n : ℕ) → (unfold ◌+◌ in D (zero + n)) → D n\nno-path n e = rw e (mk n)\n\n\
         pub data Q : Tw → Type 0 where\n  q : (t : Tw) → Q t\n"
         signature : ℕ → ℕ\nsignature n = lem n (mk n)\n",
         t : (w : W) → Q (elim w [ mk _ b ↦ b ]) → Tw\nt w x = later ({first}) (unfold same in (same yea))\n"
         t : {c : ℕ} → ℕ → ℕ → ℕ\nt {c} zero a = a\nt {c} (suc n) a = let q : t {c = c} n (ix (to (wn {n = a} (w (unfold ◌+◌ in refl))))) ≡ a = ? in a\n",
         t : ℕ → ℕ\nt n = let {bound} in {then}\n"
         tactic : (n : ℕ) → (suc n ≡ n) → ℕ\ntactic n e = let w : ℕ = unfold ◌+◌ in (zero + n) in let x : w ≡ n = rw e refl in n\n\n\
         taken : ℕ → ℕ\ntaken n = let (a, b) : ℕ × ℕ = (n, unfold ◌+◌ in (zero + n)) in let x : D b = mk a in n\n\n\
        !has("held.@unfold-2"),
        "",
        "",
        "(unfold double in refl)",
        "`c.@unfold-1` is the constant that an `unfold … in` stands for",
        "`c` does not unfold here",
        "`m.@unfold-1` is the constant that an `unfold … in` stands for",
        "`nothing` is not in scope",
        "`unfold` names definitions",
        "`◌+◌` does not unfold here",
        "a `ruleset` lists the bare names",
        "abbrev N : Type 0\nN = ℕ\n\nt : (n : ℕ) (P : N → Type 0) → P (unfold ◌+◌ in zero + n)\nt n P = ?\n",
        "abbrev twice : ℕ → ℕ\ntwice zero = zero\ntwice (suc n) = suc (suc (twice n))\n\n\
        "add1 : ℕ → ℕ\nadd1 n = unfold ◌+◌ in (suc zero + n)\n\nadd1-is : (n : ℕ) → add1 n ≡ suc n\nunfolding add1 ◌+◌\nadd1-is n = refl\n\nmod _ (A : Type 0) (a : A) where\n  k : ℕ → A\n  k n = unfold ◌+◌ in a\n\nlv {ℓ} : (A : Type ℓ) → A → A\nlv A a = unfold ◌+◌ in a\n\nlam1 : ℕ → ℕ\nlam1 = λ n. unfold ◌+◌ in (zero + n)\n\nlet1 : ℕ\nlet1 = let x : ℕ = suc zero in unfold ◌+◌ in (zero + x)\n\nlet1-is : let1 ≡ suc zero\nunfolding let1 ◌+◌\nlet1-is = refl\n\namb : ℕ\nunfolding double\namb = unfold ◌+◌ in (zero + double zero)\n\namb-is : amb ≡ zero\nunfolding amb ◌+◌\namb-is = refl\n\nnest : ℕ\nnest = unfold ◌+◌ in (zero + (unfold double in double zero))\n\nnest-is : nest ≡ zero\nunfolding nest ◌+◌ double\nnest-is = refl\n",
        "at-a-solved-blank",
        "at-the-goal",
        "bare : (n : ℕ) (e : D n) → ◌≡◌ {A = D (zero + n)} e e\nunfolding ◌+◌\nbare n e = refl\n",
        "bare",
        "beneath",
        "body",
        "both : {{n : ℕ}} → D n → D n → D n
        "bounded",
        "c : ℕ → ℕ\nc zero = zero\nc (suc k) = unfold ◌+◌ in (zero + k)\n\n\
        "cast : (n : ℕ) → D (zero + n) → D n
        "cast",
        "data Bool : Type 0 where\n  true false : Bool\n\ngg : ℕ → Bool → ℕ\ngg zero b = zero\ngg (suc n) true = suc (gg n true) + unfold ◌+◌ in (zero + n)\ngg (suc n) false = h n\n  where\n    h : (m : ℕ) → ℕ\n    h m = unfold ◌+◌ in (zero + m)\n",
        "data Le : ℕ → Type 0 where\n  z : Le zero\n  s : {n : ℕ} → Le n → Le (suc n)\n\nr : {n : ℕ} → Le n\nr {n = zero} = z\nr {n = suc n} = unfold ◌+◌ in s r\n",
        "data Vec : ℕ → Type 0 where
        "data W (n : ℕ) : Type 0 where\n  w : zero + n ≡ n → W n\n\nwn : {n : ℕ} → W n → ℕ\nwn {n} x = n\n\nix : {n : ℕ} → D n → ℕ\nix {n} x = n\n\nto : (n : ℕ) → D n\nto n = mk n\n\n\
        "decides no blank outside it); ?0",
        "decides no blank outside it); ?0",
        "decides no blank outside it); ?0",
        "f ? (unfold ◌+◌ in refl) (mk _)",
        "f _ (unfold ◌+◌ in refl) ?",
        "from lib.Low use Tw, {leaf}yea, W, mk, Q\n\nsame : Tw → Tw\nsame b = b\n\nlater : Tw → Tw → Tw\nlater a b = b\n\n\
        "g ? (λ d. unfold ◌+◌ in h d)",
        "groups",
        "half",
        "helped : ℕ → ℕ\nhelped zero = zero\nhelped (suc n) = h n\n  where\n    h : ℕ → ℕ\n    h m = unfold ◌+◌ in (zero + m)\n\nhelped-is : (n : ℕ) → helped (suc n) ≡ n\nunfolding helped ◌+◌\nhelped-is n = refl\n",
        "hn : ℕ → ℕ\nhn zero = zero\nhn (suc n) = unfold ◌+◌ double in (zero + (unfold double in double n))\n\nhx : ℕ → ℕ\nunfolding ◌+◌\nhx zero = unfold double in double zero\nhx (suc n) = unfold ◌+◌ in (zero + n)\n",
        "idx : {a : ℕ} → zero + a ≡ a → ℕ\nidx {a} p = a\n\nt : (n : ℕ) → idx {a = n} (unfold ◌+◌ in refl) ≡ n\nt n = ?\n",
        "iml : ℕ → {m : ℕ} → D m → ℕ\niml zero = λ {m}. λ e. zero\niml (suc n) = λ {m}. λ e. unfold ◌+◌ in (n + m)\n\nimy : ℕ → {m : ℕ} → ℕ → D m → ℕ\nimy zero = λ {m}. λ y e. y\nimy (suc n) = λ {m}. λ y e. unfold ◌+◌ in (n + m)\n\nimy-is : (y : ℕ) (e : D (suc zero)) → imy (suc zero) y e ≡ suc zero\nunfolding imy ◌+◌\nimy-is y e = refl\n\nskip : ℕ → {a m : ℕ} → ℕ → D a → D m → ℕ\nskip zero = λ {m = m}. λ y d e. y\nskip (suc n) = λ {m = m}. λ y d e. unfold ◌+◌ in (n + m)\n\nskip-is : (y : ℕ) (d : D zero) (e : D (suc zero)) → skip (suc zero) y d e ≡ suc zero\nunfolding skip ◌+◌\nskip-is y d e = refl\n",
        "in-a-let",
        "inner",
        "inside : suc zero ≡ suc zero\ninside = λ i. unfold ◌+◌ in (zero + suc zero)\n\noutside : suc zero ≡ suc zero\noutside = unfold ◌+◌ in (λ i. zero + suc zero)\n",
        "is a pretype or a sort",
        "lam",
        "leaf",
        "leaf-beneath",
        "lem : (n : ℕ) → D (unfold ◌+◌ in (zero + n)) → ℕ\nlem n d = zero\n\n\
        "lemma : zero ≡ zero\nlemma = refl\n\nruleset S = (unfold ◌+◌ in lemma)\n",
        "lemma : {claim}\nunfolding ◌+◌\nlemma n e = refl\n\nagain : {claim}\nunfolding ◌+◌\nagain n e = lemma n e\n"
        "let (y, v) : ℕ × ℕ = (_, n) in let z : suc y ≡ w = refl in let x : D zero = ? in n",
        "let x : ℕ = suc zero in ".repeat(100),
        "let y : ℕ = _ in let x : D y = ? in let z : suc y ≡ w = refl in n",
        "let y : ℕ = _ in let z : suc y ≡ w = refl in let x : D zero = ? in n",
        "m : ℕ → ℕ\nm zero = zero\nm (suc n) = unfold ◌+◌ in (zero + n)\n\nm-is : (n : ℕ) → m (suc n) ≡ n\nunfolding m ◌+◌\nm-is n = refl\n\nv : {k : ℕ} → D k → ℕ → ℕ\nv (mk k) zero = unfold ◌+◌ in (zero + k)\nv (mk k) (suc n) = unfold ◌+◌ in (k + n)\n\nv-is : (k : ℕ) → v (mk k) zero ≡ k\nunfolding v ◌+◌\nv-is k = refl\n\nlamc : ℕ → ℕ → ℕ\nlamc zero = λ y. y\nlamc (suc n) = λ y. unfold ◌+◌ in (n + y)\n\nlamc-is : (y : ℕ) → lamc (suc zero) y ≡ y\nunfolding lamc ◌+◌\nlamc-is y = refl\n\nw : ℕ → ℕ\nw zero = zero\nw (suc n) = unfold ◌+◌ in (zero + h n)\n  where\n    h : ℕ → ℕ\n    h x = x\n\ntwo : ℕ → ℕ\ntwo zero = unfold ◌+◌ in (zero + zero)\ntwo (suc n) = suc (unfold ◌+◌ in (zero + n)) + (unfold ◌+◌ in (n + zero))\n\npc : (n : ℕ) → n ≡ n\npc zero = refl\npc (suc n) = λ i. unfold ◌+◌ in (zero + suc n)\n",
        "m : ℕ → ℕ\nm zero = zero\nm (suc n) = unfold ◌+◌ in (zero + n)\n\nstuck : (n : ℕ) → m (suc n) ≡ n\nunfolding m\nstuck n = refl\n",
        "mod _ (n : unfold ◌+◌ in ℕ) where\n  x : ℕ\n  x = zero\n",
        "mod _ (n : ℕ) (e : unfold ◌+◌ in D (zero + n)) where\n  k : ℕ\n  k = zero\n\n  data E : Type 0 where\n\n  record W : Type 0 where\n",
        "mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr) (a b c : Pr) (kk : (P : Pr) → ent P c) where
        "named twice after this `unfold`",
        "nest : ℕ\nnest = unfold ◌+◌ in (zero + (unfold double in double zero))\n\nhalf : nest ≡ zero\nunfolding nest ◌+◌\nhalf = refl\n",
        "nest.@unfold-1",
        "no type is known for this `unfold … in`",
        "no-line",
        "no-line.@unfold-1 n e",
        "not supported here yet",
        "not",
        "one",
        "one.@unfold-1",
        "over-a-hypothesis",
        "p : ℕ → ℕ\np n = unfold ◌+◌ in {! zero + n !}\n\nq : ℕ → ℕ\nq n = let k : ℕ = unfold ◌+◌ in (zero + n) in {! k !}\n\nmutual\n  r : ℕ → ℕ\n  r zero = unfold ◌+◌ in {! zero + zero !}\n  r (suc n) = t n\n  t : ℕ → ℕ\n  t zero = let k : ℕ = unfold ◌+◌ in (zero + zero) in {! k !}\n  t (suc n) = r n\n",
        "pub data Tw : Type 0 where\n  nay yea : Tw\n\npub data W : Type 0 where\n  mk : ({word} : Tw) → Tw → W\n\n\
        "pub y : N × N\ny = (unfold f in f z, z)\n\nv : Id N y.0 z\nunfolding y\nv = Prim.refl\n";
        "r : ℕ → ℕ\nr zero = zero\nr (suc n) = let x : ℕ = r n in unfold ◌+◌ in (zero + x)\n",
        "r : ℕ → ℕ\nr zero = zero\nr (suc n) = unfold ◌+◌ in (zero + r n)\n",
        "r n",
        "r",
        "r",
        "r",
        "r",
        "record { g = f n; law = unfold f in λ c. c Prim.refl }",
        "S",
        "shut",
        "stuck",
        "stuck",
        "stuck",
        "swapped : (f g : (m n : ℕ) → (a : unfold ◌+◌ in D (zero + n)) → ℕ) → f ≡ (λ m n. g n m) → ℕ\nswapped f g e = zero\n",
        "t : (n : ℕ) (P : D (zero + n) ≡ D n → Type 0) → P (unfold ◌+◌ in refl)\nt n P = ?\n",
        "t : ℕ → ℕ\nt n = let x0 : ℕ = _ in {links}let e : x0 ≡ n = refl in x40\n"
        "t",
        "the body's constant has nothing to stand in"
        "three",
        "to (unfold ◌+◌ in honest (b + a) a) (λ (c : ℕ). c)",
        "unfold ◌+◌ in honest (b + a) a",
        "unfolding with\nt n = refl\n\nu : (n : ℕ) → with n (unfold ◌+◌ in refl) ≡ n\nu n = t n\n";
        "unswapped",
        "w : (i : 𝕀) → unfold ◌+◌ in ([ i = 0 ] → ℕ)\nw i = [ i = 0 ↦ zero ]\n",
        "w",
        "w",
        "write the line `unfolding g`",
        "wrong : suc zero ≡ zero\nwrong = λ i. unfold ◌+◌ in (zero + suc zero)\n",
        "wrong",
        "x : ℕ → ℕ\nx n = unfold n in zero\n",
        "x : ℕ\nx = let y = unfold ◌+◌ in zero in y\n",
        "x : ℕ\nx = unfold nothing in zero\n",
        "x : ℕ\nx = unfold refl in zero\n\ny : ℕ → ℕ\ny zero = zero\ny (suc n) = unfold refl ◌+◌ in (zero + n)\n",
        "x : ℕ\nx = unfold ◌+◌ ◌+◌ in zero\n",
        "x",
        "x",
        "x",
        "x",
        "x",
        "Z : Type 0\nZ = ℕ\n\nt : (n : ℕ) (P : Z → Type 0) → P (unfold Z in n)\nt n P = ?\n",
        "{:?}",
        "{PRE}held : (n : ℕ) (e : D n) → unfold ◌+◌ in (◌≡◌ {{A = D (zero + n)}} e e)\nunfolding ◌+◌\nheld n e = let k : ℕ = unfold double in double zero in ?\n\nuser : (n : ℕ) (e : D n) → unfold ◌+◌ in (◌≡◌ {{A = D (zero + n)}} e e)\nunfolding ◌+◌\nuser n e = held n e\n"
        "{PRE}keep : {{a b : ℕ}} → a ≡ b → a ≡ b → a ≡ b → ℕ\nkeep p q r = zero\n\nthree : ℕ\nthree = {lets}keep {{a = double (double (double (double (suc zero))))}} {{b = double (double (double (suc (suc zero))))}} {form} {form} {form}\n"
        "{PRE}mutual\n  g : ℕ → ℕ\n  g zero = ?\n  g (suc n) = unfold double in double n\n  f : (n : ℕ) → (unfold ◌+◌ in D (zero + n)) → ℕ\n  f zero e = zero\n  f (suc n) e = g n\n\nuser : (n : ℕ) → D n → ℕ\nunfolding ◌+◌\nuser n e = f n e\n"
        "{pre}r : ℕ → ℕ\nr n = const2 (idD _ ?) (mk (unfold ◌+◌ in (zero + n)))\n"
        "{PRE}{}bad : ℕ → ℕ\nbad zero = zero\nbad (suc a) = unfold ◌+◌ in ({} a)\n",
        "{refused:?}"
        "{refused:?}"
        "{steps:?}"
        "{stopped}"
        "{THEN}t : (x y : ℕ) → zero + x ≡ y\nt x y = then (unfold ◌+◌ in refl) assumption\n"
        "{wide}later : Wide → ℕ\nlater w = next (first w)\n  where\n{first}    next : ℕ → ℕ\n    next x = unfold ◌+◌ in (zero + x)\n\naround : Wide → ℕ\naround w = unfold ◌+◌ in (zero + first w)\n  where\n{first}"
        &format!(
        &format!("no-line : {claim}\nno-line n e = refl\n"),
        &format!("t : ℕ → ℕ\nt n = let x0 : ℕ = _ in {links}x40\n"),
        &format!("{c}shut : (k : ℕ) → c (suc k) ≡ k\nshut k = refl\n"),
        &format!("{c}stuck : (k : ℕ) → c (suc k) ≡ k\nunfolding c\nstuck k = refl\n"),
        &format!("{one}stuck : one ≡ suc zero\nunfolding one\nstuck = refl\n"),
        &format!("{pre}r : (n : ℕ) → D n → ℕ\nr n e = one (unfold ◌+◌ in idD (zero + n) e)\n"),
        &format!("{text}{tried}"),
        &held.goals[0].context[k]
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("(unfold ◌+◌ in D (zero + n))", "◌+◌", "HOLE", "D (0 + n)"),
        ("(λ (d : D _). let x : D n = ? in n) (mk w)", "d : D w"),
        ("a-type", "◌+◌`, which does not unfold here", Some("◌+◌")),
        ("apart", holds, None),
        ("both (λ i. pr (FORM)) e", "`pr (t.@unfold-1 n)`", is),
        ("call", "`c.@unfold-1` is the constant", Some("c ◌+◌")),
        ("D (FORM)", "twice", "HOLE", "D (0 + n)"),
        ("D (FORM)", "◌+◌", "HOLE", "D (0 + n)"),
        ("ends", "`p.@unfold-1` is the constant", Some("◌+◌")),
        ("field", "`D w.1` has `w.1` there", Some("◌+◌")),
        ("held", "expected type `w ≡ n`", Some("◌+◌")),
        ("later (mk (FORM)) e", "≟ `t.@unfold-1 n`", is),
        ("let w : ℕ = FORM in both (λ i. pr w) e", "`pr w`", holds),
        ("let w : ℕ = FORM in let y : D w = _ in n", "type `D w`"),
        ("let w : ℕ = FORM in want w", "`Sz w`", holds),
        ("let y : D (FORM) = _ in n", crate::report::A_FORMS_CONSTANT),
        ("signature", "`lem.@unfold-1` is the constant", Some("◌+◌")),
        ("tactic", holds, Some("◌+◌")),
        ("taken", "`D b` has `b` there", Some("◌+◌")),
        ("w : ℕ × ℕ = (n, FORM)", "D w.0 × D w.1", "D n × D w.1"),
        ("want (FORM)", "`Sz (t.@unfold-1 n)`", is),
        ("ℕ", "double", "unfold id in at ℕ n (HOLE)", "id n ≡ n"),
        ("ℕ", "id", "at ℕ n (HOLE)", "id n ≡ n"),
        ("ℕ", "◌+◌", "nest n (HOLE)", "D (suc (nest.@unfold-1 n))"),
        (c.decls.into_iter().find(|d| d.name == "t")).expect("reported")
        (h.status, h.goals.len(), h.errors.len()),
        (h.status, h.goals.len(), h.errors.len()),
        (it.goals[0].goal_text()).contains(crate::report::A_FORMS_CONSTANT)
        (status("held"), status("user")),
        (Status::Admitted, Status::Rejected),
        (Status::HasHoles, 1, 0)
        (Status::HasHoles, 1, 0)
        (Status::HasHoles, Status::Admitted)
        (three(Some(most)).0, three(Some(most - 1)).0),
        )
        ))
        ))),
        ))),
        ))),
        )),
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
        );
        );
        );
        );
        );
        );
        );
        .auxiliary
        .collect()
        .collect();
        .collect();
        .collect();
        .decls
        .expect("reported")
        .find(|d| d.name == "one")
        .iter()
        .iter())
        .map(|d| {
        .map(|i| {
        .map(|k| format!("  f{k} : D (unfold ◌+◌ in (zero + zero))\n"))
        .map(|k| format!("let x{k} : ℕ = unfold ◌+◌ in (x{} + x{0}) in ", k - 1))
        // (a blank serves for the name that no text can write)
        // (a blank that stays open under a form is refused)
        []
        []
        []
        []
        []
        ] {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        assert!(
        assert!(
        assert!(e < 200_000 && k < 400_000, "{n}: {e} and {k} steps");
        assert!(e < 60_000 && k < 20_000, "{n}: {e} and {k} steps");
        assert!(has("t.@unfold-1.@unfolding") && !has("t.@unfold-2.@unfolding"));
        assert!(has(1) && !has(2), "{of}");
        assert!(probe.fits, "{name}: {probe:?}");
        assert!(said.contains(&format!("`{shown}`")), "{said}");
        assert!(said.contains(shows) && said.contains(says), "{said}");
        assert!(said.contains(shows), "{said}");
        assert!(said.contains(shows), "{said}");
        assert!(shown.contains(lines), "{shown}");
        assert!(text.starts_with("P (t.@unfold-1 n)"), "{text}");
        assert!(ty.contains("Q.Nat.Two"), "{cold:?}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!((pasted.errors, pasted.obligations), (vec![], vec![]));
        assert_eq!((t.errors.len(), t.goals.len()), (0, 1), "{body}");
        assert_eq!(d.status, Status::Admitted, "{n}: {:?}", d.errors);
        assert_eq!(g.context_text(), "n : ℕ\nw ≔ … : ℕ");
        assert_eq!(g.context_text(), format!("n : ℕ\nw ≔ … : ℕ\n{line}"));
        assert_eq!(g.goal_text(), "D n");
        assert_eq!(g.goal_text(), shown);
        assert_eq!(hole.errors, [], "{shown}");
        assert_eq!(hole.goals[0].goal.as_ref().expect("shown").glued, shown);
        assert_eq!(idle.count(), 1, "{name}: {notes:?}");
        assert_eq!(refused(&c), []);
        assert_eq!(said.contains("@unfold-"), says == is, "{said}");
        assert_eq!(said.contains("@unfold-"), shows.contains('@'), "{said}");
        assert_eq!(said.contains("@unfold-"), shows.contains('@'), "{said}");
        assert_eq!(shown, "D (lem.@unfold-1 n) × D (lem.@unfold-2 n)");
        assert_eq!(tried, line, "{name}");
        at {ℓ} : (A : Type ℓ) (a : A) → ◌≡◌ {A = A} (unfold id in id a) a → ℕ\nat A a e = zero\n\n\
        both : {a b : ℕ} → pr a ≡ pr a → a ≡ b → ℕ\nboth p e = zero\n\n\
        c : (i j k : 𝕀) → [ i = 0 ∨ j = 0 ] → ℕ\nc i j k = part k (unfold ◌+◌ in zero) (unfold double in double zero)\n";
        c.decls
        c.decls
        check_file(&text, stack)
        check_file_with(&holed, options)
        check_file_with(&text, CheckOptions::under(limits))
        check_file_with(&text, opts)
        check_file_with(&text, opts)
        check_file_with(&text, opts)
        crate::report::obligations_text("t", &t(body).obligations, |_| String::new()).concat()
        data Is (x : R) : Type 0 where\n\nabbrev again : R → R\nagain x = record { g = x.g; law = x.law }\n\n";
        DefBody::Checked(_)
        for first in [
        format!("(both {{n = n}} (mk n) {t})")
        format!("let a1 : {first} in {}", String::from_iter(lets))
        g.def(held).expect("admitted").body,
        id {ℓ} : {A : Type ℓ} → A → A\nid a = a\n\n\
        if !body.starts_with("unfold") {
        later : {a b : ℕ} → D (pr a) → a ≡ b → ℕ\nlater d e = zero\n\n\
        let (e, k) = (d.steps.elaboration, d.steps.kernel);
        let (e, k) = (d.steps.elaboration, d.steps.kernel);
        let _lies = super::TheDoorLies::here();
        let body = body.replace("FORM", "unfold ◌+◌ in (zero + n)");
        let c = crate::session::check_with(&text, "lib.App", &mut resolve, options);
        let c = run(&format!(
        let c = run(&format!(
        let c = run(&format!("{f}t : ℕ\nt = {body}\n"));
        let cache = crate::session::Cache { dir, threads: 0 };
        let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
        let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
        let d = c.decls.iter().find(|d| d.name == name).expect("reported");
        let first = "let Prim : Tw = yea in Prim";
        let g = beneath_a_let("w : ℕ = FORM", then);
        let g = beneath_a_let(bound, "let x : D n = ? in n");
        let g = beneath_a_let(bound, &format!("let x : {stated} = ? in n"));
        let has = |n: &str| c.globals.lookup(&super::own(n)).is_some();
        let has = |n: u32| (c.globals.lookup(&super::own(&format!("{of}.@unfold-{n}")))).is_some();
        let help = decl(name).unfolding_help.as_ref();
        let hole = t("?");
        let idle = notes
        let it = c.decls.iter().find(|d| d.name == name).expect("reported");
        let lets = (1..long).map(|k| format!("let a{} : {} in ", k + 1, next(k)));
        let limits = antt_terms::store::Limits::on(stack);
        let limits = max_steps.map_or(limits, |n| limits.with_max_steps(n));
        let lines = "w ≔ suc (t.@unfold-1 n) : ℕ\ny ≔ t.@unfold-1 n : ℕ";
        let mut resolve =
        let notes = &c
        let of = of.replace("FORM", "unfold ◌+◌ in (zero + n)");
        let options = CheckOptions {
        let options = CheckOptions {
        let opts = CheckOptions {
        let opts = CheckOptions {
        let opts = CheckOptions {
        let pasted = t(&format!("let x : {shown} = ? in x"));
        let probe = d.goals[0].probe.as_ref().expect("a probe");
        let refused = refused(&spoiled);
        let said = decl(name).errors[0].words();
        let said = t("Type 0").errors[0].words().into_owned();
        let said = t(body).errors[0].words().into_owned();
        let said = text(body);
        let shown = beneath_a_let("w : ℕ = suc (FORM)", then).context_text();
        let shown = goal(of, "unfold ◌+◌ in lem n ?");
        let shown = shown.replace("(nest.@unfold-1 n)", "_");
        let spoiled = antt_terms::with_large_stack(move |stack| {
        let t = c.decls.iter().find(|d| d.name == "t").expect("reported");
        let t = c.decls.iter().find(|d| d.name == "t").expect("reported");
        let t = |hole: &str| {
        let text = format!(
        let text = format!(
        let text = goal(data);
        let tried = help.and_then(|help| help.line.as_ref()?.strip_prefix("unfolding "));
        lines("", true),
        lines("", true),
        lines("nay as Prim, ", true),
        lines_of_a_case("Prim", leaf, first, cache.then(|| dir.clone()))
        matches!(&refused[..], [(n, _)] if n == "swapped"),
        nest : (n : ℕ) → D (unfold ◌+◌ in suc (unfold double in double (zero + n))) → ℕ\nnest n d = zero\n\n";
        panic!("no face")
        panic!("{refused:?}")
        pub record R : Type 0 where\n  pub g : N\n  pub law : ¬ ¬ Id N g g\n\nabbrev pub r : N → R\n\
        r n = record { g = f n; law = unfold f in λ (c : ¬ Id N n n). c Prim.refl }\n\n\
        record Sz (n : ℕ) : Type 0 where\n  size : ℕ\n\n\
        refused(&run(
        refused(&run(&format!(
        refused(&run(&format!(
        refused(&run(&format!(
        refused(&run(&format!("record R : Type 0 where\n{fields}"))),
        refused.len() == 3 && refused.iter().all(told),
        std::fs::read(cache.records_path_of("lib.App")).expect("written")
        stopped.contains("the names of the definitions to unfold"),
        super::KERNEL_ONLY_ID
        super::KERNEL_ONLY_PRE,
        types.contains(&format!(
        unfoldable pub x : At (unfold f in f z)\nx = record { n = _; p = Prim.refl }\n\nu : N\nu = x\n";
        w a = (unfold g in Prim.refl, Prim.refl)\n";
        want : (n : ℕ) → ⦃s : Sz n⦄ → ℕ\nwant n = n\n\n";
        words,
        words,
        words,
        }
        }
        })
        })
        })
        })
        });
        };
        };
        };
        };
        };
        };
    (c.decls.iter().filter(|d| d.status != Status::Admitted))
    (d.status, d.steps)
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
    .collect();
    .map(|a| &*a.name)
    // (a field that was solved to the constant of the signature is another term where `x` is shut)
    // (a name that unfolds everywhere already is idle, as on a line: a note, once)
    // (a trial run with the name on the line is not refused for the form)
    // (an end is moved under the dimension, and a refusal inside it keeps its place)
    // (but it is for a form over another name)
    // (nor for a later function of a block, or for the body around it, whose contexts are shorter)
    // (nothing holds the fields of an abstract definition to one element)
    // (one constant for a form, however often its text is read)
    // (the `let`s make its elaboration dearer than all above it)
    // (the call's blank is read by what is forced)
    // each `let` holds a form that names the one before
    // each value is used once; a short text doubles a few times
    // its second, so `g` with its first two exchanged is no `f` (`unswapped`, above, differs in that alone)
    // one pair of entries for each form, however many names the group has
    // the later name's type is the first's, not the first's with the binders over the form mixed up: `g`'s third argument hangs on
    // what a blank is solved with after the hole
    // where the constant computes, a form computed with `w` as a variable would stop short
    // with a hole in it nothing is lifted, and the hole is one goal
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
    ];
    a : (unfold ◌+◌ in D (zero + zero)) → B → A
    antt_terms::with_large_stack(move |stack| check_file(&text, stack))
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!cold.is_empty());
    assert!(!goal(&once, "unfold ◌+◌ in lem n ?").contains('@'));
    assert!(!has("Bad.@unfold-1"));
    assert!(!has("t.@unfold-1") && has("u.@unfold-1") && !has("u.@unfold-2"));
    assert!(!refused.errors[0].words().contains('@'));
    assert!(!said[0].1.contains("write the line"), "{said:?}");
    assert!(3 * largest.kernel < steps.kernel, "{steps:?}");
    assert!(at > PRE.len() + wrong.find("up n").expect("the end"));
    assert!(bad.steps.kernel > 0, "{:?} {:?}", bad.steps, bad.errors);
    assert!(c.globals.lookup(&super::own("m.@unfold-1")).is_some());
    assert!(c.globals.lookup(&super::own("m.@unfold-2")).is_none());
    assert!(c.globals.lookup(&super::own("plain.@unfold-1")).is_none());
    assert!(c.stopped.is_none(), "{:?}", c.stopped);
    assert!(g.context_text().contains("w ≔ 0 + n : ℕ"));
    assert!(g.context_text().ends_with("w ≔ … : ℕ"), "{g:?}");
    assert!(g.goal_text().contains(crate::report::A_FORMS_CONSTANT));
    assert!(g.goal_text().contains(crate::report::A_FORMS_CONSTANT));
    assert!(g.lookup(&super::own("@{one.@unfold-1}")).is_none());
    assert!(has("f.@unfold-1") && !has("f.@unfold-2"));
    assert!(has("g.@unfold-1") && !has("g.@unfold-2"));
    assert!(has("held.@unfold-1") && has("held.@unfold-1.@unfolding"));
    assert!(has("two.@unfold-1") && !has("two.@unfold-1.@unfolding"));
    assert!(has("two.@unfold-2") && has("two.@unfold-2.@unfolding"));
    assert!(has("W.@unfold-2") && has("E.@unfold-3") && has("A.@unfold-2"));
    assert!(holds(&cold.1, "Prim"), "{cold:?}");
    assert!(holds(&edited.1, "Prim'"), "{edited:?}");
    assert!(largest.kernel < largest.elaboration, "{largest:?}");
    assert!(matches!(
    assert!(rank(held) < rank(chi) && rank(chi) < rank(item("one")));
    assert!(records(dir.join("report")) == records(dir.join("check")));
    assert!(reused);
    assert!(shown.contains("D (r.@unfold-1 n)"), "{shown}");
    assert!(steps.kernel > 0, "{steps:?}");
    assert!(text.contains("wn {n = a} (w _)"), "{text}");
    assert!(text.contains(crate::report::A_FORM_LEFT_BLANK), "{text}");
    assert!(text.starts_with("idx {a = n} _ ≡ n"), "{text}");
    assert!(text.starts_with("with n _ ≡ n"), "{text}");
    assert!(w.contains(words), "{w}");
    assert!(w.steps.elaboration < 1_500_000, "{:?}", w.steps);
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!((h.errors.len(), h.goals.len()), (0, 1), "{:?}", h.errors);
    assert_eq!([says("a"), says("b"), says("c")], [true, true, false]);
    assert_eq!(aux.len(), 3, "{aux:?}");
    assert_eq!(bad.status, Status::Rejected);
    assert_eq!(c.decls.last().expect("t").status, Status::HasHoles);
    assert_eq!(cold, warm);
    assert_eq!(d.errors[0].span.text(&whole), "unfold ◌+◌ in zero");
    assert_eq!(edited, (true, lines("nay as Prim, ", false).1));
    assert_eq!(formatted, "x : ℕ\nx = unfold ◌+◌ double in zero\n");
    assert_eq!(g.context_text(), "n : ℕ\nu ≔ … : ℕ\nv ≔ n : ℕ");
    assert_eq!(g.context_text(), format!("n : ℕ\n{line}"));
    assert_eq!(g.goal_text(), "D (w + n)  (computed: D (n + n))");
    assert_eq!(g.goal_text(), "D w");
    assert_eq!(goal("n + n", &calls), format!("D {names}"));
    assert_eq!(goal("n + n", &own), "D w");
    assert_eq!(h.goals[0].unfolding, ["◌+◌"]);
    assert_eq!(n, name);
    assert_eq!(names, ["shut", "Bad"]);
    assert_eq!(names, ["shut"]);
    assert_eq!(refused(&c), []);
    assert_eq!(refused(&c), []);
    assert_eq!(refused(&c), []);
    assert_eq!(refused(&c), []);
    assert_eq!(refused(&c), []);
    assert_eq!(refused(&c), []);
    assert_eq!(refused(&c), []);
    assert_eq!(refused(&c), []);
    assert_eq!(refused(&c), []);
    assert_eq!(refused(&c), []);
    assert_eq!(refused(&c), []);
    assert_eq!(refused(&c), []);
    assert_eq!(refused(&c), []);
    assert_eq!(refused(&c), []);
    assert_eq!(refused(&c), []);
    assert_eq!(refused(&c), []);
    assert_eq!(refused(&c), []);
    assert_eq!(refused(&c), []);
    assert_eq!(refused(&c), []);
    assert_eq!(refused(&c), []);
    assert_eq!(refused(&c), []);
    assert_eq!(refused(&run(&pasted)), []);
    assert_eq!(said.matches("is the constant that").count(), 1, "{said}");
    assert_eq!(sealed.body, DefBody::Sealed);
    assert_eq!(status, Status::Admitted);
    assert_eq!(status, Status::Rejected);
    assert_eq!(ts.get(face), Tm::CofSym(item("@{◌+◌}")));
    assert_eq!(user.status, Status::Admitted, "{user:#?}");
    assert_eq!(value(2), "let a1' : ℕ = n in suc a1'");
    assert_eq!(value(200), "t.@unfold-199 n");
    assert_eq!(warm, (true, cold.1));
    b : (unfold ◌+◌ in D (zero + zero)) → A → B
    cache: Option<std::path::PathBuf>,
    first: &str,
    for (body, shows) in [
    for (body, shows, says) in [
    for (bound, stated, shown) in [
    for (name, shows, line) in [
    for (of, line, body, shown) in [
    for (then, line) in [
    for (ty, body) in &cold {
    for (word, leaf) in [("nay", "nay, "), ("Prim", "nay as Prim, ")] {
    for body in [
    for body in [
    for bound in ["w : ℕ = FORM", "w : ℕ = suc (FORM)"] {
    for data in [
    for k in ["_", "zero"] {
    for n in [
    for n in ["held", "header", "open_till_later", "path"] {
    for name in ["p", "q", "r", "t"] {
    for name in ["x", "y"] {
    for of in [&doubling(24), &twice, &by_a_let] {
    for of in all {
    for then in [
    leaf: &str,
    let (_, cold) = run(dir.join("report"), true);
    let (cold, warm, edited) = (
    let (form, lets) = (
    let (g, ts) = (&c.globals, c.globals.terms());
    let (held, chi) = (item("one.@unfold-1.@unfolding"), item("one.@unfold-1"));
    let (reused, warm) = run(dir.join("check"), true);
    let (status, steps) = three(None);
    let (status, steps) = three(Some(largest.elaboration - 1));
    let [(n, w)] = &refused[..] else {
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let after = format!(
    let again =
    let all = [
    let at = c.decls.last().expect("F").errors[0].span.start as usize;
    let aux: Vec<&str> = (c
    let bad = c.decls.iter().find(|d| d.name == "bad").expect("reported");
    let behind = "g : {k : ℕ} (d : D k) → d ≡ d → ℕ\ng d e = zero\n\nt : ℕ\nt = g (unfold ◌+◌ in mk zero) assumption\n";
    let bound = "y : ℕ = _ in let w : ℕ = unfold ◌+◌ in (y + n)";
    let bound = bound.replace("FORM", "unfold ◌+◌ in (zero + n)");
    let by_a_let = format!("let f : ℕ → ℕ = λ x. x + x in {}", nest("f (", 24, "n"));
    let c = "c : ℕ → ℕ\nc = elim [ zero ↦ zero | suc k ↦ unfold ◌+◌ in (zero + k) ]\n\n";
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run(
    let c = run("abbrev arg : (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → ℕ
    let c = run("abbrev Loop : (A : Type 0) → A → Type 0
    let c = run("both : {n : ℕ} → D n → D n → D n
    let c = run("f : ℕ → ℕ\nf = elim [ zero ↦ unfold double in double zero | suc n ↦ n ]\n");
    let c = run("g : ℕ × ℕ → ℕ
    let c = run("h : ℕ → ℕ\nh zero = zero\nh (suc n) = unfold ◌+◌ in ?\n");
    let c = run("h : ℕ\nh = unfold ◌+◌ in ?\n");
    let c = run("k : {A : Type 0} → (A → ℕ) → A → ℕ\nk f a = f a\n\nl : (n : ℕ) → n ≡ suc n → ℕ ≡ ℕ\nl n e = refl\n
    let c = run("one : (x y : unfold ◌+◌ in D (zero + zero)) → x ≡ y → ℕ
    let c = run("one : ℕ\none = unfold ◌+◌ in (zero + suc zero)\n");
    let c = run("plain : ℕ\nunfolding ◌+◌\nplain = unfold ◌+◌ in (zero + zero)\n");
    let c = run("record W0 : Type 0 where
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!("{said}t n = ?\n"));
    let c = run(&format!("{said}t n = let g : with n _ ≡ n = ? in g\n"));
    let c = run(text);
    let c = run(wrong);
    let calls = format!("unfold ◌+◌ in both ({}) ?", nest("g (", 24, "mk n"));
    let chain = |first: &str, next: &dyn Fn(usize) -> String, long: usize| {
    let claim = "(n : ℕ) (e : D n) → unfold ◌+◌ in (◌≡◌ {A = D (zero + n)} e e)";
    let d = c.decls.iter().find(|d| d.name == "c").expect("reported");
    let d = c.decls.iter().find(|d| d.name == "three");
    let d = d.expect("reported");
    let decl = |name: &str| c.decls.iter().find(|d| d.name == name).expect("reported");
    let dir = std::env::temp_dir().join(format!("antt-unfold-in-lines-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-unfold-in-prim-{}", std::process::id()));
    let dord = "dord : {n : ℕ} → D n → (k : ℕ) → ℕ\ndord (mk n) zero = zero\ndord (mk n) (suc k) = unfold ◌+◌ in (k + n)\n\n";
    let doubling = |k| chain("ℕ = n", &|k| format!("ℕ = a{k} + a{k}"), k) + &format!("a{k}");
    let f = "f : (k : ℕ) → zero + k ≡ k → D k → ℕ\nf k e d = zero\n\ng : (k : ℕ) → (D k → ℕ) → ℕ\ng k h = zero\n\nh : {k : ℕ} → D k → ℕ\nh d = zero\n\n";
    let f = "f : (k : ℕ) → zero + k ≡ k → ℕ → D k → ℕ\nf k e n d = zero\n\n";
    let fields: String = (0..20)
    let first = "    first : Wide → ℕ\n    first none = zero\n    first (five a b c d e) = unfold ◌+◌ in (a + b)\n";
    let formatted = crate::fmt::format(src, antt_terms::StackBudget::UNLIMITED).expect("formats");
    let g = &t("later (mk (FORM)) ?").goals[0];
    let g = beneath_a_let("(u, v) : ℕ × ℕ = (FORM, n)", "let x : D n = ? in n");
    let g = beneath_a_let("w : D n → ℕ = λ d. FORM", "let x : D (w (mk n)) = ? in n");
    let g = beneath_a_let("w : ℕ = FORM", under);
    let g = beneath_a_let(bound, "let x : D w = ? in let z : y ≡ n = refl in n");
    let goal = format!("{lets}sep z30 z30");
    let goal = |of: &str, body: &str| t(of, body).goals[0].goal.clone().expect("shown").glued;
    let goal = |text: &str| run(text).decls.last().expect("t").goals[0].goal_text();
    let h = c.decls.iter().find(|d| d.name == "h").expect("reported");
    let h = c.decls.iter().find(|d| d.name == "h").expect("reported");
    let h = c.decls.iter().find(|d| d.name == "h").expect("reported");
    let has = |n: &str| c.globals.lookup(&super::own(n)).is_some();
    let has = |n: &str| c.globals.lookup(&super::own(n)).is_some();
    let has = |n: &str| c.globals.lookup(&super::own(n)).is_some();
    let has = |n: &str| c.globals.lookup(&super::own(n)).is_some();
    let has = |n: &str| c.globals.lookup(&super::own(n)).is_some();
    let has = |n: &str| c.globals.lookup(&super::own(n)).is_some();
    let held = t("n + n", &(chain("ℕ = n", &next, 200) + "unfold ◌+◌ in ?"));
    let holds = "`w` holds an `unfold … in`, which computes only where `◌+◌` is unfolded";
    let holds = "holds an `unfold … in`, which computes only where `◌+◌` is unfolded";
    let holds = |types: &[String], binder: &str| {
    let holed = format!("{PRE}h : (x y : unfold ◌+◌ in D (zero + ?)) → ℕ\nh x y = zero\n");
    let idle = "abbrev pub q : N → N → R\nq m n = r n\n\nv : (m n : N) → Is (again (q m n)) → Is (q m z)\nv m n x = x\n";
    let idle = idle.replace(
    let inside = format!("{k}t : ℕ\nt = k (unfold ◌+◌ in (zero, zero))\n");
    let is = "`t.@unfold-1` is the constant that an `unfold … in` stands for";
    let item = |n: &str| g.lookup(&super::own(n)).unwrap_or_else(|| panic!("no {n}"));
    let k = "k : {A : Type 0} → A → ℕ\nk a = zero\n\n";
    let largest = steps.largest_task;
    let largest = three(None).1.largest_task;
    let lets: String = (1..=30)
    let line = "w ≔ λ d. t.@unfold-1 n : D n → ℕ";
    let lines = |leaf: &str, cache: bool| {
    let links: String = (1..=40)
    let list = (0..1500).fold("nil".to_string(), |t, _| format!("(cons zero {t})"));
    let long = (0..100).fold("a".to_string(), |t, _| format!("(a + {t})"));
    let low = format!(
    let many = (0..100).fold("(mk n)".to_string(), |t, _| {
    let matched = "abbrev pub m : N × N → R\nm (a, b) = record { g = f z; law = unfold f in λ c. c Prim.refl }\n";
    let most = largest.elaboration.max(largest.kernel);
    let names = nest("(g.@unfold-1 ", 24, "n");
    let names: Vec<String> = refused(&c).into_iter().map(|it| it.0).collect();
    let names: Vec<String> = refused(&c).into_iter().map(|it| it.0).collect();
    let nest = |f: &str, deep, of| format!("{}{of}{}", f.repeat(deep), ")".repeat(deep));
    let next = |k| format!("ℕ = unfold ◌+◌ in suc a{k}");
    let next = |k| format!("ℕ × ℕ = (n + a{k}.1, a{k}.0)");
    let once = chain("ℕ × ℕ = (n, n)", &next, 200) + "a200.0";
    let one = "one : ℕ\none = unfold ◌+◌ in (zero + suc zero)\n\n";
    let other = other.replace("unfold g in Prim.refl", "unfold f in f a");
    let other = tried.replace("Id N (g a) a × Id", "N × Id");
    let own = doubling(24);
    let own = format!("let w : ℕ = unfold ◌+◌ in ({own}) in unfold ◌+◌ in both (mk w) ?");
    let pasted = with("Is (record { g = f n; law = (r n).law })");
    let pre = "abbrev idD : (k : ℕ) → D k → D k\nidD k e = e\n\nabbrev const2 : {k : ℕ} → D k → D k → ℕ\nconst2 a b = zero\n\n";
    let pre = "abbrev idD : (k : ℕ) → D k → D k\nidD k e = e\n\nabbrev one : {k : ℕ} → D k → ℕ\none a = zero\n\n";
    let pre = "abbrev pr : ℕ → ℕ\npr zero = zero\npr (suc n) = n\n\n\
    let pre = "twice : ℕ → ℕ\nunfolding ◌+◌\ntwice n = n + n\n\n\
    let rank = |d| g.def(d).expect("admitted").unfold_rank;
    let records = |dir| {
    let refused = refused(&run(
    let refused = refused(&run(
    let refused = refused(&run(text));
    let refused = t(&doubling(9), "unfold ◌+◌ in lem n (Type 0)");
    let run = |dir: std::path::PathBuf, for_a_report| {
    let said = "with : (n : ℕ) → zero + n ≡ n → ℕ\nwith n p = n\n\nt : (n : ℕ) → with n (unfold ◌+◌ in refl) ≡ n\n";
    let said = decl("no-path").errors[0].words();
    let said = refused(&run(&format!("{text}{other}")));
    let says = |name: &str| {
    let sealed = g.def(chi).expect("admitted");
    let shown = format!(
    let shut =
    let solved = "pub record At (a : N) : Type 0 where\n  pub n : N\n  pub p : Id N n a\n\n\
    let src = "x : ℕ\nx = unfold   ◌+◌  double   in  zero\n";
    let status = |n: &str| {
    let stopped = format!("{:?}", run("x : ℕ\nx = unfold in zero\n").stopped);
    let t = c.decls.iter().find(|d| d.name == "t").expect("reported");
    let t = |body: &str| {
    let t = |of: &str, body: &str| {
    let text = "abbrev N : ℕ → Type 0\nN k = ℕ\n\nf : {k : ℕ} (x : N k) → k ≡ double x → ℕ\nf x e = x\n\nt : ℕ\nt = f (unfold double in zero) refl\n";
    let text = "part : (i : 𝕀) → ([ i = 0 ] → ℕ) → ℕ → ℕ\npart i p n = n\n\n\
    let text = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nunfoldable pub f : N → N\nf n = n\n\n\
    let text = c.decls.last().expect("t").goals[0].goal_text();
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!("{PRE}add1 : ℕ → ℕ\nadd1 n = unfold ◌+◌ in (suc zero + n)\n");
    let text = format!("{PRE}{text}");
    let text = goal(
    let text = goal(
    let text = |body: &str| {
    let Tm::SubTy(_, face, _) = ts.get(sealed.ty) else {
    let to = "to : {A : Type 0} → A → (A → ℕ) → ℕ\nto a f = f a\n\n";
    let told = |(_, w): &(String, String)| w.contains("in the parameters of a `mod _` block");
    let tried = "pub g : N → N\ng n = n\n\nunfoldable pub w : (a : N) → Id N (g a) a × Id N (g a) a\n\
    let twice = nest("(λ (x : ℕ). x + x) (", 24, "n");
    let under = "unfold ◌+◌ in (let x : D (w + n) = ? in n)";
    let user = c.decls.iter().find(|d| d.name == "user").expect("reported");
    let value = |k: usize| {
    let w = (c.decls.iter().find(|d| d.name == "w")).expect("a report");
    let whole = format!("{PRE}{text}");
    let wide = "data Wide : Type 0 where\n  none : Wide\n  five : ℕ → ℕ → ℕ → ℕ → ℕ → Wide\n\n";
    let with = |ty: &str| format!("{text}t : (n : N) → Is (again (r n)) → {ty}\nt n x = x\n");
    let words = "this `unfold … in` uses the result of a recursive call";
    let wrong = "data F : ℕ → Type 0 where
    let x : ℕ = _ in let r : ℕ = many h (unfold Fine in zero) in let e : x ≡ zero = refl in r
    only(
    only(
    only(
    only(
    only(
    only(
    only(
    only(
    only(
    only(
    only(
    only(
    only(
    only(
    only(
    only(
    only(
    only(
    only(
    only(
    only(
    only(
    only(
    only(&after, "t", "`assumption`");
    only(&format!("{said}{again}"), "u", "t.@unfold-1 n");
    only(&format!("{text}{idle}"), "v", "law = (q m n).law");
    only(&format!("{text}{matched}"), "m", "an `unfold … in` opens");
    only(&format!("{text}{shut}"), "v", "y.@unfold-1");
    only(&format!("{text}{solved}"), "u", "At x.@unfold-1");
    only(&inside, "t", "a tuple is checked against a type not yet");
    only(&with("Is (r (s n))"), "t", "law = (r n).law");
    only(behind, "t", "the implicit argument {k} of `g`");
    only(text, "c", "antt reads this `unfold … in` more than once");
    only(text, "t", "the implicit argument {k} of `f`");
    run(dir.join("check"), false);
    t.goals[0].clone()
    word: &str,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
  -- the form's type holds a blank that the argument before it has solved, and the kernel takes no metavariable
  -- the type of an entry that the form depends on
  a : k ([ 0 = 1 ↦ unfold ◌+◌ in zero ])
  at : (n : ℕ) → F n
  at-a-solved-blank : ent ({goal}) c → ent a c
  at-a-solved-blank h = pick h (unfold hide in h)
  at-the-goal : ent ({goal}) c
  at-the-goal = unfold hide in kk _
  b : K (g p ≡ p.0) (simp lem)
  bad : (unfold ◌+◌ in D (zero + zero)) → (X : Type 1) → Bad
  c d : (n : ℕ) → D (unfold ◌+◌ in (zero + n)) → E
  cons : {{n : ℕ}} → ℕ → Vec n → Vec (suc n)
  data A : Type 0 where
  data B : Type 0 where
  e : (n : ℕ) → (unfold ◌+◌ in D (zero + n)) → E (unfold ◌+◌ in (zero + n))
  hide : Pr → Pr
  hide x = sep b x
  in-a-let : ent a c
  in-a-let = let g : Pr = {goal} in let h : ent g c = unfold hide in kk _ in kk a
  k : ℕ
  k : ℕ → L
  l : (n : ℕ) → Loop L (k (unfold ◌+◌ in (zero + n)))
  ln : (n : ℕ) (i : 𝕀) → H [ i = 0 ↦ pt (unfold ◌+◌ in (zero + n)) | i = 1 ↦ pt n ]
  nil : Vec zero
  open q use k
  over-a-hypothesis : ent ({goal}) c → ent ({goal}) c
  over-a-hypothesis h = unfold hide in h
  p : (n : ℕ) → Path (F (suc n)) (at (suc n)) (up n (at (suc n)))
  p : D (at_zero (λ (x : D (second (unfold ◌+◌ in (zero + zero)) zero)). zero))
  p : D (unfold ◌+◌ in (zero + n))
  pick : {{P : Pr}} → ent P c → ent P c → ent a c
  pick _ _ = kk a
  pt : ℕ → H
  q : W0
  r : D k
  s : (n : ℕ) → E n → (unfold ◌+◌ in D (zero + n)) → E n
  up : (n : ℕ) → F n → F (suc n)
"
"
"
");
");
");
");
");
");
");
",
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
#[track_caller]
) -> (bool, Vec<String>) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `unfold ḡ in e` (spec §4.15).
/// `(x y : A)` reads `A` once for each name. A form in `A` is lifted for the first name alone, and `x` and `y` have one type: `x ≡ y` is
/// `leaf` goes into the header beside what the text names: it is empty, or a leaf that ends in ", ". `first` is a term of `t`'s body.
/// `mk nay b ↦ b`, in which `nay` is read as the constructor. The control binds nothing. So too for the word `Prim`, which is always the
/// `text` has one declaration that is not admitted, `name`, and its error holds `words`.
/// A `let`'s value that holds the constant is left out, since the text has it. It stays where it tells where a constant comes from that
/// A `let`'s variable brings its value, so it has a holder, and a value that stays open is told as it is in any other body.
/// A `mutual` block that stands by its signatures takes their constants with it: that of a later member's signature goes in, and that of a body does not.
/// A `where` function is read once, in its clause's own variables.
/// A blank that was made outside the form is not settled by what holds only inside it.
/// A chain of solutions that the form's type names once is read through its value, in steps by its length: no `let` would shorten it.
/// A check that refuses its entry was work too: what it took is in the declaration's report.
/// A form in dead text is never read.
/// A form that is a field of what other modules see is printed as that field, and the print reads back.
/// A form that unfolds nothing new is what follows its `in`, at the second reading as at the first: inside another form, and beside one
/// A form that waits for what a hole leaves open stands as a hole, wherever the hole is written.
/// A goal leaves the value out, and writes the constant by the `let`, also where the form still waits when the hole is met.
/// A goal that shows the constant, in its type or only in its context, says that it does not paste back.
/// A goal whose type comes to name the constant after the hole was met keeps a text that names it.
/// A goal writes the constant by a `let` that holds it, and computes with the `let`'s name where the constant is stuck.
/// A hole in a form in such a clause is a goal at the leaf.
/// A hole in the form: its goal is shown with the symbols among what it assumes, and nothing is lifted.
/// A line of the report depends on whether a `use` line brings an item under `Prim`. Under a header that brings none the binder keeps the name `Prim`. Once a line
/// A probe's runs admit the declaration and withdraw it again, between its first run and its admission.
/// A recursive call inside the form is refused, as in a `where` function, outright or through a `let`; its result can be handed in.
/// A refusal writes the constant by a `let` that holds it, and the help with `unfolding` tries what the form names.
/// A signature that is well formed only where `◌+◌` unfolds; the `unfolding` line below it is for the clauses alone.
/// A try that is dropped takes its reading of a form with it, and the number.
/// a type or a blank's solution shows.
/// a type. So it is in a signature, in a body, at the leaf of a clause that matches (where this was an internal error), for a form
/// and in a λ's annotation.
/// and over the group's record they are the same lines. No record holds them: a check that prints none writes the same records.
/// another form.
/// argument. That they differ is a bug of antt's, and a gate that goes by the kind or the verdict hears it.
/// At a partial type no boundary can be put, so the form is refused where it stands, whatever else the declaration writes.
/// body's; what comes after it is checked against that signature.
/// brings a constructor under the word, the record is still taken, and the lines are those of a check with no cache.
/// Checks `three`, which writes one `unfold … in` three times, under `max_steps` if given, and returns its status and steps.
/// Each form of the chain waits for the one before it.
/// else: a pattern looks at no such binder. The lines are printed while the group is in hand. Guards against such a line as
/// Every declaration of a `mod _` block reads the block's parameters for itself.
/// face is the symbol of what is unfolded. The constant has no symbol of its own.
/// first segment of a qualifier as well, where a line brings a constructor under it (guards against `mk Prim b ↦ b`).
/// fit in a task's steps.
/// For a proof a goal shows `_`, which pastes back. Anything else, and a refusal, keeps the name.
/// in a term's place, beneath binders of `A`'s own, in the type of such a binder, in a group inside the group, under a dimension,
/// in a type, as an argument, beneath further binders, faces and forms, in a binder group's type, and in a clause that matches. The license holds in each branch.
/// in memory keeps its sharing there, by `let`s, once it is too large to write as a tree. As trees, thirty doublings would not
/// It equals what follows `in` exactly where what it names unfolds.
/// Of a form and a check that both wait to the end, the check is told, unless it waits for the form.
/// One argument at both ends of a path constructor is one point, also where it holds a form.
/// outside any elaboration. They write an item of a module below a qualifier's module as a goal does, `Q.Nat.Two`,
/// sides begin in different places.
/// task and refused at one step less.
/// Text beneath a face that splits is read once for each branch, and the type that constructors share once for each constructor. Where two readings meet, the later constant is the earlier one: in a term and
/// The blank in the form's type is solved by a term that holds the form.
/// The check of a written clause holds what was lifted to the text: what follows `in` is read again and compared with the constant, also where the form waits for a later
/// The check of a written clause reads the binders of a `λ {x}.` that begins the right-hand side as patterns, so the two readings' right-hand
/// The check of the written clauses reads a bare `elim`'s cases again, and makes no constant.
/// The clause's own variables are found by the order in which the check binds them, which is by dependency and not as they are written.
/// The constants are numbered as their texts are read, however long a form waits.
/// The constants keep their names where what follows an `in` is too long once its `let`s are written out, and the goal is computed in few steps.
/// The declarations that are not admitted, each with its first error's words.
/// The editor's run, which records a type at every name.
/// The form is lifted to two items ahead of its declaration: a definition that holds what follows `in`, and a sealed constant whose
/// The form is made a constant as soon as it is read, closed over what it depends on, so its type and those entries' types go to the kernel. A type whose parts are shared
/// The form stands in a case of an `elim [ … ]` with no scrutinee: such a function is the clauses that it abbreviates, read once. The license holds: the case computes only where what the form names is unfolded too.
/// The form stands in a record's parameters and fields, in a constructor's fields, indices and faces, in a `mutual` block of data types, on an `open` line and in the line of a `com`.
/// The form's type names one solved blank at two hundred places. It is bound by a `let` there, also under an `unfolding` line and under a dimension.
/// The goal of `t n = let {bound} in {then}`, where `FORM` stands for an `unfold … in`.
/// The kernel checks each entry of a form in a task of its own, and the step limit is held against each task. So with three like forms
/// the largest kernel task is under a third of the kernel tasks' sum, and the declaration is admitted at a limit equal to its largest
/// The layer of a record grows with its forms.
/// The license holds: what it stands for computes only where its names are unfolded. Text that is dropped (`Dropped`'s annotation) may hold a form. A declaration that is refused leaves no constant behind.
/// The names are an `unfolding` line's, held to the same.
/// The parser, the formatter and the reserved word.
/// The report of a declaration lists the constants that stand for its forms, each with its type and body. The session itself prints those lines,
/// The rest of §4.15's "Not yet" that a text is known to reach, each by the words in which it is refused.
/// The right-hand side of a clause that matches is read twice: at the clause compiler's leaf, where the form is lifted, and by the check of
/// the written clause, which finds the constant again.
/// Those lines name no binder of an `elim`'s case like a constructor that the header brings, also where the declaration binds that spelling somewhere
/// Under `--allow-holes` a declaration that stands by its signature takes with it the constants that the signature names, and not the
/// Under `λ i.` at a path type the path's ends are carried inward. The constant is stuck outside its face, so it has them by its type.
/// under a line.
/// What follows `in` is one node: it stands in the constant's own type, and nothing holds it. The forms are numbered as they come.
/// What is printed when the declaration ends writes the constant by a `let` too; and a refusal on instances or of a match says what the constant is.
/// What it depends on of its context: variables, a module's parameters, level parameters, a `let`, an enclosing line's symbols,
/// What one clause's leaf says of its variables is not kept for the next clause's `where` block.
/// What the check of an entry took is kept as soon as it ends. So it is reported where a limit ends the elaboration later.
/// Where all that it names unfolds already, the form is what follows `in`, and nothing is lifted.
/// Where the constant computes, a print has what follows the `in`, and each such type is taken when it is pasted back.
/// Where the form cannot stand yet, or ever, it is refused in words.
/// Whether `t`'s report came from a record, and the types in its lines, one of which holds `t`'s `elim`. The first field of `mk` is named `word`.
/// Written out, each of these took over 770,000 steps in the elaborator and 1,290,000 in the kernel.
/// ℕ, paths with `refl`, an abstract `◌+◌` and `double`, and a family `D` over ℕ.
abbrev At : {A : Type 0} → A → Type 0
abbrev at_zero : (D zero → ℕ) → ℕ
abbrev into : ℕ → Shut
abbrev k : ([ 0 = 1 ] → ℕ) → Type 0
abbrev K : (A : Type 0) → A → Type 0
abbrev second : ℕ → ℕ → ℕ
abbrev w0 : ℕ → W0
arg i j = suc (unfold ◌+◌ in (zero + zero))
At a = ℕ
at_zero g = g (mk zero)
back : Shut → ℕ
back x = x
beneath : (f g : (n : ℕ) → unfold ◌+◌ in D (zero + n)) → f ≡ g → ℕ
beneath f g e = zero
body : ℕ → ℕ
body n = let p : (x y : unfold ◌+◌ in D (zero + n)) → x ≡ y → ℕ = λ x y e. n in n
both : {A : Type 0} → (A → A → ℕ) → ℕ
both f = zero
both x _ = x
both x _ = x
bounded : (x y : ◌≡◌ {A = zero ≡ zero} (λ i. unfold ◌+◌ in (zero + zero)) refl) → x ≡ y → ℕ
bounded x y e = zero
c : (k : 𝕀) → ℕ
c k = let y = com 0 1 (i. unfold ◌+◌ in ℕ) (unfold ◌+◌ in zero) [ k = 0 ↦ j. unfold ◌+◌ in zero ] in k0
cast n d = let y : D (zero + n) = _ in let r : D n = unfold ◌+◌ in y in r
computes : (k : ℕ) → back (into k) ≡ k
computes k = refl
const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrefl {a = a} = λ _. a\n\ninfixl 6 ◌+◌\n◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\ndouble : ℕ → ℕ\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n\ndata D : ℕ → Type 0 where\n  mk : (n : ℕ) → D n\n\n";
const THEN: &str = "then : {a b c : ℕ} → a ≡ b → b ≡ c → a ≡ c\nthen {a = a} p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ _. a | i = 1 ↦ j. q j ]\n\n";
data Bad : Type 1 where
data E : Type 0 where
data E : ℕ → Type 0 where
data H : Type 0 where
data L : Type 0 where
deep : (i j k : 𝕀) → [ i = 0 ∨ j = 0 ] → [ j = 0 ∨ k = 1 ] → ℕ → ℕ
deep i j k = λ n. suc (unfold ◌+◌ in (n + (unfold double in double zero)))
ends : (n : ℕ) → Loop L (l n 0)
ends n = l n
Fine : {{n : ℕ}} → D n → Type 0
Fine : ℕ → Type 0
Fine _ = ℕ
Fine _ = ℕ
fn a_blank_made_outside_is_not_solved_inside() {
fn a_block_that_stands_by_its_signatures_takes_their_constants_with_it() {
fn a_body_of_one_node_has_no_holder() {
fn a_chain_of_forms_that_wait_is_not_read_as_a_tree() {
fn a_chain_of_solutions_is_not_written_out_twice() {
fn a_check_that_is_left_is_told_before_a_form_that_waits() {
fn a_constant_keeps_its_name_where_what_follows_in_is_too_long() {
fn a_constant_that_computes_is_written_as_what_follows_in() {
fn a_declaration_with_a_probe_and_a_form_is_judged() {
fn a_dropped_try_leaves_no_reading_behind() {
fn a_form_at_a_type_whose_parts_are_shared_writes_no_tree() {
fn a_form_at_both_ends_of_a_path_constructor_is_one_constant() {
fn a_form_in_a_bare_elims_case_is_lifted_once() {
fn a_form_in_a_modules_parameters_is_refused() {
fn a_form_in_dead_text_takes_nothing_from_a_tactic() {
fn a_form_in_the_type_of_a_binder_group_is_lifted_once() {
fn a_form_that_unfolds_nothing_new_is_read_twice_like_any_text() {
fn a_form_that_waits_for_a_hole_is_no_refusal() {
fn a_form_that_waits_for_itself_names_the_blank() {
fn a_form_that_waits_has_the_number_that_it_has_with_the_blank_written() {
fn a_form_whose_readings_cannot_be_made_to_agree_is_refused_where_it_stands() {
fn a_forms_long_type_binds_a_solution_once() {
fn a_goal_leaves_the_constant_of_a_proof_blank() {
fn a_goal_never_shows_an_entrys_number() {
fn a_goal_that_shows_the_constant_says_that_it_does_not_paste_back() {
fn a_goal_writes_a_form_that_waited_by_its_let() {
fn a_goal_writes_the_constant_by_the_let_that_holds_it() {
fn a_hole_in_a_form_in_a_clause_that_matches_is_a_goal() {
fn a_hole_in_the_form_is_a_goal_under_its_symbols() {
fn a_leafs_reading_ends_with_the_leaf() {
fn a_lets_variable_has_a_holder() {
fn a_record_with_many_forms_is_admitted() {
fn a_recursive_call_inside_the_form_is_refused() {
fn a_refusal_writes_the_constant_and_asks_for_what_it_waits_for() {
fn a_right_hand_side_that_begins_with_an_implicit_binder() {
fn a_signature_that_stands_alone_takes_its_constants_with_it() {
fn a_strict_field_is_printed_as_the_field() {
fn a_value_that_holds_the_constant_is_left_out() {
fn a_where_function_of_a_clause_that_matches_holds_the_form() {
fn beneath_a_let(bound: &str, then: &str) -> crate::report::Goal {
fn late_prints_write_the_constant_by_a_let_and_say_what_it_is() {
fn lines_of_a_case(
fn only(text: &str, name: &str, words: &str) {
fn readings_of_one_form_agree_where_they_meet() {
fn refused(c: &Checked) -> Vec<(String, String)> {
fn run(text: &str) -> Checked {
fn the_check_of_a_clause_reads_the_form_again() {
fn the_check_of_each_entry_is_reported_as_a_task_of_its_own() {
fn the_check_that_refuses_an_entry_is_reported_too() {
fn the_checks_of_the_entries_are_reported_where_a_limit_ends_the_elaboration() {
fn the_clauses_variables_are_found_whatever_their_order() {
fn the_form_computes_where_what_it_names_unfolds() {
fn the_form_is_a_sealed_constant_under_the_symbols_of_what_it_unfolds() {
fn the_form_is_closed_over_what_it_depends_on() {
fn the_form_is_parsed_and_formatted() {
fn the_form_stands_in_a_case_of_a_bare_elim() {
fn the_form_stands_in_a_clause_that_matches() {
fn the_form_stands_in_a_signature() {
fn the_form_stands_in_data_types_records_and_open_lines() {
fn the_names_are_held_to_what_a_lines_are() {
fn the_other_places_where_the_form_cannot_stand() {
fn the_recording_run_sees_the_form() {
fn the_reports_lines_are_made_anew_once_the_header_brings_a_constructor_under_the_word_prim() {
fn the_reports_lines_are_written_as_a_goal_is_and_are_the_same_from_the_record() {
fn the_reports_lines_name_no_cases_binder_like_a_constructor_that_the_declaration_binds_anew() {
fn three(max_steps: Option<u64>) -> (Status, DeclSteps) {
fn under_a_dimension_the_boundary_is_in_the_constants_type() {
fn where_it_unfolds_nothing_new_the_form_is_its_body() {
fn where_the_form_cannot_stand_it_is_refused_in_words() {
g p = p.0
group : (i j : 𝕀) (x y : D (stuck i j ([ i = 0 ∨ j = 0 ↦ unfold ◌+◌ in zero ]))) → x ≡ y → ℕ
group : (k : 𝕀) → (x y : At (com 0 1 (i. unfold ◌+◌ in ℕ) (unfold ◌+◌ in zero) [ k = 0 ↦ j. unfold ◌+◌ in zero ])) → ℕ
group i j x y e = zero
group k x y = x
groups : (f g : (a b : unfold ◌+◌ in D (zero + zero)) → a ≡ b → ℕ) → f ≡ g → ℕ
groups f g e = zero
header : (a : ℕ) → D {long} → ℕ
header a h = many h (unfold Fine in suc zero)
held : (a : ℕ) → D {long} → ℕ
held a h = many h (unfold Fine in suc zero)
inner : (f g : (m n : ℕ) → (a : unfold ◌+◌ in D (zero + n)) → ℕ) → f ≡ g → ℕ
inner f g e = zero
into k = unfold Shut in k
K A a = ℕ
k u = ℕ
lam : ℕ
lam = both (λ (x y : unfold ◌+◌ in D (zero + zero)). zero)
leaf (suc n) = let p : (x y : unfold ◌+◌ in D (zero + n)) → x ≡ y → ℕ = λ x y e. n in n
leaf : ℕ → ℕ
leaf zero = zero
leaf-beneath (suc n) = let p : (x y : (a : ℕ) → unfold ◌+◌ in D (zero + a)) → x ≡ y → ℕ = λ x y e. n in n
leaf-beneath : ℕ → ℕ
leaf-beneath zero = zero
lem : (x y : ℕ) → g (x, y) ≡ x
lem x y = refl
len : {{n : ℕ}} → Vec n → Fine n → ℕ
len _ _ = zero
Loop A a = a ≡ a
many : {{n : ℕ}} → D n → Fine {many} → ℕ
many _ _ = zero
mutual
named : (zero ≡ zero) → (j : 𝕀) → ℕ → (m : 𝕀) → ℕ
named p j (suc a) m = hcom 0 1 a [ m = 0 ∨ j = 0 ↦ _. let b : ℕ = unfold ◌+◌ in (p m + p j) in a ]
named p j zero m = zero
one x y e = zero
open w0 (unfold ◌+◌ in (zero + zero)) use k as k0
open_till_later : (a : ℕ) → D {long} → ℕ
open_till_later a h =
opened : (i : 𝕀) → arg i 0 ≡ suc zero
opened : (n : ℕ) → D n → E n
opened i = refl
opened n d = e n d
path : (a : ℕ) → D {long} → (i : 𝕀) → ℕ [ ]
path a h = λ i. many h (unfold Fine in zero)
record Dropped : Type 0 where
record R (p : ℕ × ℕ) : Type 0 where
record W (n : ℕ) (x : unfold ◌+◌ in D (zero + n)) : Type 0 where
second m n = n
shut : (i : 𝕀) → arg i 0 ≡ suc zero
shut : (n : ℕ) → D n → E n
Shut : Type 0
Shut = ℕ
shut i = refl
shut n d = e n d
stuck : (i j : 𝕀) → ([ i = 0 ∨ j = 0 ] → ℕ) → ℕ
stuck i j w = zero
swap (c n x) = d n x
swap (d n x) = c n x
swap : E → E
t (suc n) = first_of (rw (l n (unfold ◌+◌ in assumption)), assumption)
t : ℕ → ℕ
t zero = zero
three : (x y z : D (unfold ◌+◌ in (zero + zero))) → x ≡ z → ℕ
three x y z e = zero
tube : ℕ → (i j : 𝕀) → ℕ
tube n i j = hcom 0 1 (zero + n) [ j = 1 ∨ i = 0 ↦ k. let p : zero + n ≡ n = unfold ◌+◌ in refl in p k ]
tube zero i j = zero
two : (n : ℕ) → D (zero + n) → D n
two n d = both (unfold ◌+◌ in d) (unfold ◌+◌ in mk (zero + n))
typed : (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → (x y : unfold ◌+◌ in D (zero + zero)) → x ≡ y → ℕ
typed i j x y e = zero
u : ℕ × ℕ → ℕ → ℕ
u p (suc n) = k (λ q. elim p.0 [ zero ↦ unfold ◌+◌ in q.1 + n | suc m ↦ m ]) p
u p zero = zero
unfolding back
unfolding double
unfolding double
unfolding double both
unfolding g
unfolding Shut
unfolding ◌+◌
unfolding ◌+◌ double
unswapped : (f g : (m n : ℕ) → (a : unfold ◌+◌ in D (zero + n)) → ℕ) → f ≡ (λ m n. g m n) → ℕ
unswapped f g e = zero
use antt_terms::globals::DefBody;
use antt_terms::syntax::Tm;
use crate::session::{CheckOptions, Checked, DeclSteps, Status, check_file, check_file_with};
w : ℕ
w = len {list} (unfold Fine in zero)
w0 n = record { k = n }
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
