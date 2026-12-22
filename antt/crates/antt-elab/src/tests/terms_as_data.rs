




















































                "i = 0 ∨ (i = 1 ∨ j = 0)",
                "i = 0 ∨ (i = 1 ∨ j = 0)",
                "i = 1",
                "j = 0",
                "this tube starts with `false` (at `{at}`), but the cap is `true` there"
                &json!("formula"),
                &json!("formula"),
                &Value::Null
                &Value::Null,
                ("lib.Low".to_string(), low.to_string()),
                ("lib.Other".to_string(), other),
                (kind == "BoundaryMismatch").then(|| told(&c, "cap"))
                .all(|t| (t["sort"] == json!("formula")) == marked),
                .all(|t| t["beneath"].as_str() == Some(beneath)),
                .any(|it| matches!(it, crate::elab::error::Related::NotInScope { .. })),
                .iter()
                _ => None,
                _ => None,
                crate::elab::error::Related::NotInScope { name } => Some(name.clone()),
                let c = check_with(src, "lib.App", modules, CheckOptions::under(limits));
                let kind = c.decls.last().expect("cap").errors[0].kind.name();
                let limits = antt_terms::store::Limits::on(stack).with_max_steps(steps);
                let modules = &mut MemoryModules(Default::default());
                Part::Import(import) => Some((**import).clone()),
               cap : (i : 𝕀) → N\ncap i = hcom 0 1 (s (s (s (s z)))) [ i = 0 ↦ j. dbl (s (s z)) ]\n";
             abbrev two : ℕ → ℕ\ntwo k = plus k zero\n\n\
             data I3 : Type 0 where\n  pt : ℕ → ℕ → I3\n  seg : (n k : ℕ) (i : 𝕀) → I3 [ i = 0 ↦ pt n k | i = 1 ↦ pt n k ]\n\n\
             f : I3 → ℕ\nf (pt n k) = two (plus n k)\nf (seg m {field} i) = m\n"
             g : («←» : ℕ → ℕ) (n : ℕ) → Q (suc («←» n))\ng «←» n = {body}\n"
             t : (p : ℕ) → Tag p → Box (λ y. plus p y) → ℕ\nt (suc _) g b = take g b refl\nt zero g b = zero\n",
             t : Box (λ y. suc (plus x y)) → ℕ\nt b = take b refl\n",
             t : Box (λ y. y) → ℕ\nt b = take _ b refl\n",
             t : Vec Bool zero → ℕ\nt b = take b refl\n",
             take : {c : ℕ} → (d : ℕ) → Box (λ y. plus c d) → Id ℕ c zero → ℕ\ntake d b e = zero\n\n\
             take : {c : ℕ} → Box (λ y. plus c y) → Id ℕ c (suc zero) → ℕ\ntake b e = zero\n\n\
             take : {c n : ℕ} → Tag n → Box (λ y. plus c (plus x (plus n y))) → Id ℕ c (suc zero) → ℕ\ntake g b e = zero\n\n\
            !(p.errors[0].related.iter())
            "(i : 𝕀) (j : 𝕀)",
            "(i j : 𝕀) (φ : 𝔽) → [ φ ] → Bool",
            "(i j : 𝕀) → [ i = 0 ] → Bool",
            "(i j : 𝕀) → [ i = 0 ∨ i = 1 ∨ j = 0 ] → Bool",
            "(i j : 𝕀) → [ j = 0 ] → Bool",
            "[ ]",
            "[ i = 0 ↦ true ]",
            "[ i = 0 ↦ true ]",
            "[ i = 0 ↦ true ]",
            "[ φ ∨ i = 1 ] → ([ φ ∨ i = 1 ] → Bool)",
            "[ φ ∨ i = 1 ↦ [ j = 0 ↦ true ] ]",
            "abbrev t : (i j : 𝕀) (φ : 𝔽) → {signature}\nt i j φ = {system}\n"
            "beneath `(i : 𝕀)`, on the face `i = 0` this path constructor, η-expanded, is `a`, but the extension (path) type requires `b` there"
            "computed as far as they go, the two values are `m` (found) and `plus (plus m k) 0` (required): "
            "computed as far as they go, the two values are `m` (found) and `plus (plus m k) 0` (required): "
            "data Q : ℕ → Type 0 where\n  mk : (n : ℕ) → Q n\n\n\
            "f : (m : ℕ) → IB m → ℕ → ℕ → ℕ\nf m ib a = λ z. a\nf m (il i) a = λ z. suc a\n",
            "f : (m : ℕ) → IB m → ℕ → ℕ → ℕ\nf m ib a b = a\nf m (il i) a b = b\n",
            "f : (m : ℕ) → IB m → ℕ → ℕ\nf m ib = λ z. m\nf m (il i) = λ z. z\n",
            "f : (m : ℕ) → IB m → ℕ → ℕ\nf m ib = λ z. z\nf m (il i) = λ z. suc z\n",
            "ghost use {{ {} using ({}) }}",
            "i = 0",
            "i = 1",
            "i j φ"
            "i j"
            "n (i : 𝕀)",
            "p : (i j : 𝕀) → S [ i = 0 ↦ seg zero j | i = 1 ↦ a | j = 0 ↦ a | j = 1 ↦ a ]\np = sq\n",
            "p : (n : ℕ) (i : 𝕀) → S [ i = 0 ↦ b | i = 1 ↦ a ]\np = seg\n",
            "plus : ℕ → ℕ → ℕ\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n\n\
            "s : (n : ℕ) (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → ℕ\ns n i j = [ {first} ↦ suc n | j = 0 ↦ suc (suc n) ]\n"
            "t : ℕ → (x : ℕ) → Vc ℕ x → ((y : ℕ) → ℕ) → ℕ\n{clause} = App _ zero v g\n{rest}"
            "take : {c : ℕ} → Vec Bool (plus c zero) → Id ℕ c (suc zero) → ℕ\ntake b e = zero\n\n\
            "where `k = 0` this tube starts with `u 0` (at `j = 0`), but the cap is `a` there"
            "x : ℕ  (not in scope: what `(← get zero)` gave; to name it, write `x ← get zero` as a statement before the one that holds the action (the actions to its left first), and `x` in the action's place)",
            "x : ℕ  (not in scope: what `(← get zero)` gave; to name it, write `x ← get zero` as a statement before the one that holds the action (the actions to its left first), and `x` in the action's place)",
            "x : ℕ",
            "x : ℕ\nx = zero\n\n\
            "x : ℕ\nx = zero\n\n\
            "x : ℕ\nx = zero\n\ndata Tag (n : ℕ) : Type 0 where\n  tag : Tag n\n\n\
            "x' : ℕ  (not in scope: what `(← get (suc zero))` gave; to name it, write `x' ← get (suc zero)` as a statement before the one that holds the action (the actions to its left first), and `x'` in the action's place)"
            "x' : ℕ  (not in scope: what `(← get zero)` gave; to name it, write `x' ← get zero` as a statement before the one that holds the action (the actions to its left first), and `x'` in the action's place)"
            "y : ℕ"
            "{binder}: {words}"
            "{K}hw : Bool → 𝕀 → Bool\nhw = λ {outer} i. let c : Bool = _ in K (hcom 0 1 c [ i = 0 ↦ {binder}. false | i = 1 ↦ {binder}. false ]) c refl\n"
            "{text}: {words}"
            "{text}: {words}"
            "{text}: {words}"
            "{text}: {words}"
            "{text}: {words}"
            "{text}: {words}"
            "{words}"
            "{words}"
            "{words}"
            "{words}"
            "{words}"
            "{words}: {entries:?}"
            && !words.contains("not in scope"),
            && long.ends_with(" …)` gave; to name it, write `x ← …` as a statement before the one that holds the action (the actions to its left first), and `x` in the action's place)")
            && long.len() < 325,
            && words.contains(" bytes]…"),
            && words.contains(" — `x` is what the nested action `(← get zero)` gave, which has no name in the text: to give it one, write `x ← get zero` as a statement before the one that holds the action (the actions to its left first), and `x` in the action's place"),
            && words.contains("; write a name there first"),
            &json!("advice")
            &json!("finding"),
            &json!("finding"),
            &json!("finding"),
            &json!("formula"),
            &json!("point"),
            &Value::Null
            &Value::Null,
            ("a", None)
            ("j = 0", Some("formula")),
            ("k = 0", Some("formula")),
            ("u 0", None),
            (o["terms"].as_array().expect("terms").iter())
            (o["terms"].as_array().expect("terms").iter()).all(|t| t["beneath"].as_str() == binder),
            )) && words.contains("decided only once a metavariable"),
            .any(|side| side.starts_with("T2 t' (t (mk2 0 0) k ")),
            .as_array()
            .as_array()
            .chain(e.message.advice().into_iter().flatten())
            .collect()
            .collect()
            .collect()
            .collect()
            .collect();
            .collect();
            .collect();
            .contains("add `ghost use { lib.Low using (c) }`")
            .count(),
            .ends_with("choose another name (`use lib.Other as …`)"),
            .expect(words);
            .filter(|it| **it == not_named)
            .filter_map(|it| match it {
            .filter_map(|part| match part {
            .filter_map(|quoted| Some(words[from..].find(quoted)? + quoted.len()))
            .filter_map(|steps| {
            .iter()
            .iter()
            .iter()
            .join("\n")
            .map(crate::report::entry_text)
            .map(|terms| &terms[..]),
            .map(|t| &t["sort"])
            .map(|t| t["text"].as_str().expect("text").to_string())
            .map(|t| t["text"].as_str().expect("text").to_string())
            .min()
            .step_by(7)
            .unwrap()
            [
            ["b", "a"],
            ["i = 0", sides[0], sides[1]],
            ["j = 0 ∧ i = 0", "suc (suc n)", "i = 0", "suc n"],
            ["λ z. suc a", "λ z. a"],
            ["λ z. suc z", "λ z. z"],
            ["λ z. z", "λ z. m"],
            ],
            ],
            ];
            _ => None,
            check_with(&src, "lib.App", modules, CheckOptions::on(stack))
            crate::message::Part::Term(term) => Some(term.nodes().count()),
            entries
            false,
            import.module,
            import.names.join(", ")
            json!({"text": "", "in": "finding", "cut": true}),
            json!({"text": "suc y", "in": "finding"}),
            json!({"text": "Vec ", "in": "finding", "cut": true}),
            json!({"text": "Vec Bo", "in": "finding", "cut": true}),
            json!({"text": "Vec ℕ (suc n)", "in": "finding"}),
            json!({"text": "x", "in": "finding"}),
            let low = [
            let modules = &mut MemoryModules(low.into_iter().collect());
            let other = "abbrev pub o : Type 1\no = Type 0\n".to_string();
            listed.all(|t| words.contains(t["text"].as_str().expect("a text"))),
            None,
            Some("x'"),
            Some("x'"),
            Some("x4"),
            sorts,
            texts_in_the_order_of(&words, &o),
            texts_in_the_order_of(&words, &o)[..3],
            true,
            true,
            true,
            vec![
            vec!["i = 0", "i = 0", "i = 0"],
            vec!["j = 0", "j = 0"],
            vec!["φ", "φ"],
            words.contains("had to wait for a metavariable"),
            words.contains("had to wait for a metavariable"),
            words.contains(&format!(
            words.contains(&format!("`{shown}` is not in scope here")),
            words.contains(&format!("beneath `{beneath}`, on the face `{face}` ")),
            {"text": "F n", "in": "finding"},
            {"text": "G n", "in": "finding"},
            {"text": "P (suc (plus n 0))", "in": "finding"},
            {"text": "P (suc n)", "in": "finding"},
            {"text": "Vec Bool n", "in": "finding"},
            {"text": "Vec ℕ (suc n)", "in": "finding"},
            })
            })
            })
         ((y : ℕ) → Q (g n) y (w y)) → (y : ℕ) → Q (g n) y (w y)\nt g F Q n e w q = rw e q\n",
         abbrev cond : (n : ℕ) → n ≡ zero → n + n ≡ zero\ncond n h = rw h refl'\n\n\
         abbrev Contr : (C : Type 1) → Type 1\nContr C = (c : C) × ((x : C) → Path C x c)\n\n\
         abbrev F : ℕ → Type 0\nF k = P (suc (plus k zero))\n\nabbrev G : ℕ → Type 0\nG k = P (suc k)\n\n\
         abbrev far : (a b : Pr) → ent a b → ent ({long}) (upd b)\nfar a b h = grw (via, h) (same (upd b))\n"
         abbrev far : (a b : Pr) → ent a b → ent ({long}) (upd b)\nfar a b h = grw (via, h) (same (upd b))\n"
         abbrev Fib : (A C : Type 1) (f : A → C) (c : C) → Type 1\nFib A C f c = (a : A) × Path C (f a) c\n\n\
         abbrev FL : ℕ → Type 0\nFL k = P ({LONG}(plus k zero){CLOSE})\n\nabbrev GL : ℕ → Type 0\nGL k = Eq ℕ ({LONG}k{CLOSE}) k\n\n\
         abbrev FQ : ℕ → Type 0\nFQ k = Q {{T = A1}} c\n\nabbrev GQ : ℕ → Type 0\nGQ k = Q {{T = B1}} c\n\n\
         abbrev FR : {{A : Type 0}} → A → ℕ → Type 0\nFR {{A = A}} a k = R A (suc (plus k zero))\n\n\
         abbrev GR : {{A : Type 0}} → A → ℕ → Type 0\nGR {{A = A}} a k = R A (suc k)\n\n\
         abbrev K : {c : Bool} → ((i : 𝕀) → Bool [ i = 0 ↦ not c | i = 1 ↦ not c ]) → Id {0} Bool c false → Bool\nK p e = true\n\n\
         abbrev line : (W : ℕ → Type 0) (P : (m : ℕ) → W m → Type 0) (n : ℕ) (v : W (n + zero)) → P (n + zero) v → P (n + zero) v\n\
         abbrev lw : Bool\nlw = K (λ i. false) refl\n",
         abbrev motive : (T : ℕ → Type 0) (Q : (m : ℕ) → T m → Type 0) (n : ℕ) (e : n + zero ≡ n) (v : T (n + zero)) → Q n (coe 0 1 (i. T (e i)) v) → Q (n + zero) v\n\
         abbrev refl' {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrefl' {a = a} = λ _. a\n\n\
         abbrev short : (a b : Pr) → ent a b → ent (upd a) (upd b)\nshort a b h = grw (via, h) (same (upd b))\n\n\
         abbrev two : ℕ → ℕ\ntwo k = plus k zero\n\n\
         abbrev undet : (f : ℕ → ℕ) (k : ℕ) → f (k + k) ≡ f zero\nundet f k = rw cond refl'\n",
         abbrev via : (P Q R : Pr) → ent P Q → ent Q R → ent P R\nvia P Q R h k = then P Q R h k\n\n\
         abbrev via : (P Q R : Pr) → ent P Q → ent Q R → ent P R\nvia P Q R h k = then P Q R h k\n\n\
         abbrev whole : M ℕ\nwhole = do ret (two (← get zero) (← get zero))\n\n\
         abbrev ◌>>=◌ : {A B : Type 0} → M A → (A → M B) → M B\n◌>>=◌ (ret a) f = f a\n\n\
         alike : (n : ℕ) → GQ n → FQ n\nalike n x = x\n",
         apart : P {tree} → P {leaf}\napart x = x\n\nsought : P {tree}\nsought = search\n"
         App : {A : Type 0} (F : A → Type 0) (a : A) → F a → ((x : A) → F x) → ℕ\nApp F a x g = zero\n\n";
         App : {A : Type 0} (F : A → Type 0) (a : A) → F a → ((x : A) → F x) → ℕ\nApp F a x g = zero\n\n\
         arity : (n : ℕ) → (Vec Bool n × ℕ) → ℕ\narity n (a , b , c) = zero\n",
         beside : ℕ → M ℕ\nbeside x = do ret (two x (two (← get zero) ?))\n\n\
         block : M ℕ\nblock = do ret (two (← do\n                        y ← get zero\n                        ret y) ?)\n\n\
         data A1 : Type 0 where\n  c : A1\n\ndata B1 : Type 0 where\n  c : B1\n\ndata Q {{T : Type 0}} : T → Type 0 where\n\n\
         data Box (f : ℕ → ℕ) : Type 0 where\n  box : Box f\n\n";
         data Box (f : ℕ → ℕ) : Type 0 where\n  box : Box f\n\n\
         data DP : ℕ → Type 0 where\n  dp : (n : ℕ) → Vc ℕ n → DP (suc n)\n\n\
         data DQ : Type 0 where\n  dq : (n : ℕ) → Vc ℕ n → DQ\n\n\
         data Dt : Type 0 where\n  dt : (t : ℕ) → Vc ℕ t → Dt\n\n";
         data ent : Pr → Pr → Type 0 where\n  same : (P : Pr) → ent P P\n  then : (P Q R : Pr) → ent P Q → ent Q R → ent P R\n\n\
         data ent : Pr → Pr → Type 0 where\n  same : (P : Pr) → ent P P\n  then : (P Q R : Pr) → ent P Q → ent Q R → ent P R\n\n\
         data Eq (A : Type 0) (a : A) : A → Type 0 where\n  refl : Eq A a a\n\n\
         data P : M ℕ → Type 0 where\n\n\
         data P : ℕ → Type 0 where\n\n\
         data P2 : Type 0 where\n  mk2 : ℕ → ℕ → P2\n\n\
         data Q : {}Unit {{0}} → Type 0 where\n\n\
         data R (A : Type 0) : ℕ → Type 0 where\n\n\
         data T2 (a b : ℕ) : Type 0 where\n  t2 : T2 a b\n\n\
         data W : ℕ → Type 0 where\n  vnil : W zero\n  vcons : {n : ℕ} → W n → W (suc n)\n\n\
         f : (u : (j : 𝕀) → P j) (a : P 0) → 𝕀 → P 1\nf u a k = com 0 1 (i. P i) a [ k = 0 ↦ j. u j ]\n\n\
         f : S → ℕ → ℕ\nf a n = n\nf b n = n\nf (seg i) n = suc n\n",
         f : {T : Type 0} → T → T → S → T\nf x y base = x\nf x y (loop i) = y\n\n\
         g : ℕ → 𝕀 → ℕ\ng a k = hcom 0 1 a [ k = 0 ↦ _. suc a ]\n",
         get : ℕ → M ℕ\nget n = ret n\n\n\
         infix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
         inside : M ℕ\ninside = do ret (two (← get zero -- a comment\n                      ) (two ( ← get ( suc zero ) ) ?))\n\n\
         late : (n : ℕ) (u : Vec Bool n) (v : (x : ℕ) → ℕ) → Type 0\nlate n u v = App _ (suc n) u v\n",
         later : M ℕ\nlater = do\n  y ← ret (suc (← get zero))\n  ret (two y ?)\n\n\
         len : {n : ℕ} → W n → ℕ\nlen vnil = zero\nlen (vcons v) = len (vcons v)\n",
         line W P n v h = simp +-zero h\n"
         long : (n : ℕ) → GL n → FL n\nlong n x = x\n\n\
         long : M ℕ\nlong = do ret (two (← get (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))))))))))))) ?)\n\n\
         mk : (i : ℕ) → Vc ℕ i\nmk zero = nl\nmk (suc i) = cn zero (mk i)\n\n\
         mod _ (x : ℕ) where\n  f : (y : ℕ) → Eq2 x (suc (suc y)) → ℕ\n  f y rfl2 = zero\n",
         motive T Q n e v q = rw e q\n\n\
         outside : P whole\noutside = ?h\n",
         p : (i : 𝕀) → S [ i = 0 ↦ b | i = 1 ↦ b ]\np = seg\n",
         p : (i : 𝕀) → S [ i = 0 ↦ b | i = 1 ↦ b ]\np = λ i. seg i\n",
         p : (n : ℕ) → Q (suc (←◌ n))\np n = ?\n\ni : (a b : ℕ) → Q (suc (◌←◌ a b))\ni a b = ?\n",
         pr2 : {a b : ℕ} → Vc ℕ a → Vc ℕ b → T2 a b\npr2 v w = t2\n\n\
         q : (n : ℕ) → G n → F n\nq n x = x\n\n\
         r : {{A : Type 0}} → (a : A) → (n : ℕ) → GR a n → FR a n\nr a n x = x\n\n\
         record P : Type 0 where\n  car : ℕ\n  vv : Vc ℕ car\n\n\
         refused : M ℕ\nrefused = do ret (the (← get zero) nil)\n\n\
         s : (n : ℕ) (g : T (suc n)) (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → Type 0\n\
         s n g i j = let A : Type 0 = _ in let h : A → ℕ = g in [ i = 0 ↦ A | j = 0 ↦ ℕ ]\n",
         sq : (i j : 𝕀) → S [ i = 0 ↦ seg zero j | i = 1 ↦ seg zero j | j = 0 ↦ a | j = 1 ↦ a ]\n\n";
         stuck : (n : ℕ) → Eq ℕ (two n) n\nstuck n = refl\n\n\
         t (mk2 (suc a) y) (suc k) (dt _ v) g = App _ zero (pr2 v (mk (t (mk2 zero zero) k (dt zero nl) g))) g\n"
         t : (a_b : ℕ) → DE → ((y : ℕ) → ℕ) → ℕ\nt a_b (de _ v) g = App _ zero v g\n",
         t : Box (λ x. x) → ℕ\nt b = take b refl\n",
         t : Box (λ y. {long}) → ℕ\nt b = take b refl\n"
         t = λ A record { car = _ ; vv = v } x' w g. App _ zero (pr2 v w) g\n",
         take : {c : ℕ} → Box (λ x. plus c x) → Id ℕ c (suc zero) → ℕ\ntake b e = zero\n\n\
         take : {{c : ℕ}} → Box (λ y. plus c y) → Id ℕ c (suc zero) → ℕ\ntake b e = zero\n\n\
         the : (n : ℕ) → Vec ℕ n → ℕ\nthe n v = n\n\n\
         tuple : (n : ℕ) → Vec Bool n → ℕ\ntuple n (a , b) = zero\n\n\
         two : ℕ → ℕ → ℕ\ntwo a b = a\n\n\
         w : (c : (C : Type 0) → Contr (Fib (Type 0) (Type 0) (λ X. X) C)) (i : 𝕀) → V i (Type 0) (Type 0) (λ X. X , c)\n\
         w : (x : {long}) → ((i : 𝕀) → Q {many}tt{}) → ℕ\nw x h = h\n",
         w c i = vin i ℕ (ℕ → ℕ)\n";
        !listed.is_empty() && listed.iter().all(|(_, beneath)| *beneath == Some("x")),
        ")".repeat(28),
        "abbrev not : Bool → Bool\nnot true = false\nnot false = true\n\n\
        "abbrev plus : ℕ → ℕ → ℕ\nplus zero k = k\nplus (suc j) k = suc (plus j k)\n\n\
        "abbrev T : ℕ → Type 0\nT zero = ℕ\nT (suc n) = T n → ℕ\n\n\
        "App : {A : Type 0} (F : A → Type 0) (a : A) → F a → ((x : A) → F x) → Type 0\nApp F a x y = ℕ\n\n\
        "con : (n : ℕ) → Vec Bool n → ℕ\ncon n true = zero\n\n\
        "data B : Type 0 where\n  {leaf} : B\n  two : B → B → B\n\ndata P : B → Type 0 where\n\n\
        "data DE : Type 0 where\n  de : (a_b : ℕ) → Vc ℕ a_b → DE\n\n\
        "data Eq2 (a : ℕ) : ℕ → Type 0 where\n  rfl2 : Eq2 a (suc a)\n\n\
        "data M (A : Type 0) : Type 0 where\n  ret : A → M A\n\n\
        "data Pr : Type 0 where\n  atom : Pr\n  upd : Pr → Pr\n\n\
        "data Pr : Type 0 where\n  atom : Pr\n  upd : Pr → Pr\n\nat : {{A : Type 0}} → A → A\nat x = x\n\n\
        "data Q : ℕ → Type 0 where\n\ninfixr 20 ←◌\n←◌ : ℕ → ℕ\n←◌ n = n\n\ninfixl 20 ◌←◌\n◌←◌ : ℕ → ℕ → ℕ\n◌←◌ a b = a\n\n\
        "data S : Type 0 where\n  a b : S\n  seg : (i : 𝕀) → S [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
        "data S : Type 0 where\n  a b : S\n  seg : (i : 𝕀) → S [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
        "data S : Type 0 where\n  a b : S\n  seg : (i : 𝕀) → S [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
        "data S : Type 0 where\n  base : S\n  loop : (i : 𝕀) → S [ i = 0 ↦ base | i = 1 ↦ base ]\n\n\
        "data {long} : Type 0 where\n  t : {long}\n  l : (i : 𝕀) → {long} [ i = 0 ↦ t | i = 1 ↦ t ]\n\n\
        "far : ℕ → ℕ\nfar n = n\n\n\
        "infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\n\
        "P : 𝕀 → Type 0\nP i = ℕ\n\n\
        "plus : ℕ → ℕ → ℕ\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n\n\
        "s : ℕ → ℕ\ns n = n\n\nq : (i : 𝕀) → ℕ [ i = 0 ↦ {deep} | i = 1 ↦ zero ]\nq i = zero\n"
        "t : (g : ℕ → ℕ) (F : ℕ → ℕ → Type 0) (Q : (m y : ℕ) → F m y → Type 0) (n : ℕ) (e : Path ℕ (g n) n) (w : (y : ℕ) → F (g n) y) → \
        "t : (k : ℕ) → ((y : ℕ) → ℕ) → ℕ\nt zero g = zero\nt (suc k) g = App _ zero (cn (t k g) nl) g\n",
        "t : (k : ℕ) → Vc ℕ k → (k : ℕ) → Vc ℕ k → ((x : ℕ) → ℕ) → ℕ\nt k v = λ k w g. App _ zero v g\n",
        "t : (k : ℕ) → Vc ℕ k → (k : ℕ) → Vc ℕ k → ((x : ℕ) → ℕ) → ℕ\nt k v = λ k w g. App _ zero w g\n",
        "t : (m : ℕ) → DP (suc (suc m)) → ((x : ℕ) → ℕ) → ℕ\nt m (dp bx v) g = App _ zero v g\n",
        "t : DQ → ((y : ℕ) → ℕ) → ℕ\nt (dq _ v) g = h zero\n  where\n    h : ℕ → ℕ\n    h x = App _ zero v g\n",
        "t : P2 → ℕ → Dt → ((y : ℕ) → ℕ) → ℕ\n{CLAUSES}\
        "t {x} : (A : Type x) → P → (x' : ℕ) → Vc ℕ x' → ((y : ℕ) → ℕ) → ℕ\n\
        "{:?}",
        "{:?}",
        "{begun}"
        "{line}"
        "{long}"
        "{PATHS}\
        "{said}"
        "{shown}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}"
        "{words}: {listed:?}"
        "{}",
        "{}",
        "{}",
        "{}",
        "ℕ → ℕ"
        &cut[0][cut[0].len() - 80..]
        &format!("{HEAD}{text}")[at.start as usize..at.end as usize],
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("[ φ ] → ([ φ ] → Bool)", "[ φ ↦ [ ] ]"),
        ("[ φ ] → ([ φ ] → Bool)", "[ φ ↦ [ i = 0 ↦ true ] ]"),
        ("_", "x", "x = 0"),
        ("arity", "Vec Bool n × ℕ"),
        ("b", "i", "i = 0"),
        ("b", "j", "j = 0"),
        ("con", "Vec Bool n"),
        ("line", "P (+-zero n i) v", "(i : 𝕀)"),
        ("motive", "Q x v", "x"),
        ("t _ x v g", ""),
        ("t zero x v g", "t (suc k) x v g = zero\n"),
        ("tuple", "Vec Bool n"),
        (&*cut, Some("x")),
        (1..400)
        (d.errors[0].related).contains(&crate::elab::error::Related::NotInScope { name })
        (e.message.found().iter())
        (f.errors[0].related.iter())
        (goal(name).context.iter())
        (o["terms"].as_array().expect("terms").iter()).all(|t| t.get("beneath").is_none()),
        (r.errors[0].related.iter())
        (words, listed)
        (words, listed)
        )
        )
        )),
        ));
        ));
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
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        .as_array()
        .as_array()
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .iter()
        .iter()
        .map(|terms| &terms[..]),
        .map(|t| &t["sort"])
        .map(|t| (t["text"].as_str().expect("text"), t["beneath"].as_str()))
        .map(|t| (t["text"].as_str().expect("text"), t["beneath"].as_str()))
        .map(|t| (t["text"].as_str().expect("text"), t["sort"].as_str()))
        .map(|t| t["text"].as_str().unwrap())
        .map(|t| t["text"].as_str().unwrap().to_string()))
        .unwrap()
        // (a formula says that it is one; a term says nothing)
        // (the solver's reason names it so too)
        // a variable
        // nothing covers it
        // the empty system
        // two branches are bare: the advice says "each"
        1,
        [
        [
        [
        [
        [
        [
        [
        ["i = 0 ∨ i = 1", "i = 0 ∨ i = 1", "i = 1", "i = 1"],
        ["i = 0", "1", "0"],
        ["i = 0", "false", "not false"],
        ["i = 0", "false", "true"],
        ["i = 0", "n", "0", "suc n"],
        ["i = 0", "suc n", "n"],
        ["i = 0", "ℕ", "ℕ → ℕ"],
        ["ℕ", "T n", "j = 0", "ℕ", "T n"],
        [("i = 0", beneath), ("a", beneath), ("b", beneath)],
        ]
        ]
        ]
        ]
        ]
        ])
        ]),
        ],
        ],
        ],
        ],
        _ => None,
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
        assert!(!words.contains("not in scope"), "{clause}: {words}");
        assert!(!words.contains("not in scope"), "{text}: {words}");
        assert!((100..most).contains(&longest), "{name}: {longest}");
        assert!(listed.contains(&"Vc ℕ x".to_string()), "{clause}: {words}");
        assert!(not_among.is_none_or(by_its_name), "{words}");
        assert!(said.is_none_or(|said| words.contains(&said)), "{words}");
        assert!(shown.starts_with(&format!("{name}'")), "{words}");
        assert!(words.contains("already holds"), "{words}");
        assert!(words.contains("had to wait for a metavariable"), "{words}");
        assert!(words.contains("must agree where they overlap"), "{words}");
        assert!(words.contains(&format!("beneath `{beneath}`, ")), "{words}");
        assert!(words.ends_with(&format!(": `{built}`")), "{words}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(d.errors[0].expected().as_deref(), Some(ty), "{words}");
        assert_eq!(listed.last().unwrap()["text"], built, "{words}");
        assert_eq!(terms, ["i = 0", "dbl 2", "j = 0", "4"], "{words}");
        assert_eq!(texts_in_the_order_of(&words, &o), [ty], "{words}");
        assert_eq!(texts_in_the_order_of(&words, &o), listed, "{words}");
        assert_eq!(words.contains("beneath"), said.is_some(), "{words}");
        begun["cut"] == true && text.starts_with(&long[..1_000]) && text.len() < long.len(),
        check_with(&src, "lib.App", modules, CheckOptions::on(stack))
        CLOSE = ")".repeat(60),
        context("beside"),
        context("block")
        context("block")[0].contains("gave; to name it, write `x ← …` as a statement"),
        context("inside"),
        context("later"),
        crate::report::terms_within(message, 100, 15),
        crate::report::terms_within(message, 6, 100),
        cut[0].ends_with(antt_text::print::CUT_MARKER),
        e.lines_spelling(0, &theirs)
        e.words()
        e.words()
        e.words()
        entries.iter().all(|t| t["sort"] == json!("formula")),
        format!(
        format!(
        format!("{:?}", d.goals[0].goal)
        format!("{long} × (").repeat(28) + "(",
        from += [format!("`{text}`"), format!("`[{text}] → …`")]
        from += words[from..].find(&quoted).expect(&words) + quoted.len();
        given.len()
        json!([
        json!([
        json!([{"module": "lib.Low", "names": ["a_b"], "line": "from lib.Low use a_b"}])
        json!([{"module": "lib.Low", "names": ["c"], "line": "from lib.Low use c"}]),
        json!([{"module": "lib.Other", "names": [], "as": "…", "line": "use lib.Other as …"}]),
        json!([{"text": "FL n", "in": "finding"}, {"text": "GL n", "in": "finding"}]),
        json!([{"text": "plus n 0", "in": "finding"}, {"text": "n", "in": "finding"}])
        json!({"text": long, "in": "finding"}),
        late("n : ℕ\nn = zero\n\nt : DQ → ((y : ℕ) → ℕ) → ℕ\nt (dq _ v) g = App _ zero v g\n");
        late("t : (n : ℕ) → Vc ℕ n → DQ → ((x : ℕ) → ℕ) → ℕ\nt n w (dq _ v) g = App _ zero v g\n");
        late("t : (n : ℕ) → Vc ℕ n → DQ → ((x : ℕ) → ℕ) → ℕ\nt n w (dq _ v) g = App _ zero w g\n");
        let (words, _) = told(&c, "hw");
        let (words, listed) = late(&format!(
        let (words, o) = told(&c, "f");
        let (words, o) = told(&c, "p");
        let (words, o) = told(&c, "s");
        let (words, o) = told(&c, "t");
        let (words, o) = told(&c, "t");
        let (words, o) = told(&c, "t");
        let (words, o) = told(&c, "t");
        let (words, o) = told(&c, "t");
        let (words, o) = told(&c, name);
        let (words, o) = told(&c, name);
        let by_its_name = |said: &str| binder.is_some_and(|x| said.ends_with(&format!("`{x}`")));
        let c = check(&format!(
        let c = check(&format!(
        let c = check(&format!(
        let c = check(&format!("abbrev t : {signature}\nt {names} = {system}\n"));
        let c = check(&format!("{DATA}{text}"));
        let c = check(&format!("{IB}{text}"));
        let c = check(&format!("{PRE}{text}"));
        let c = check(&format!("{PRE}{text}"));
        let c = check(&format!("{PRE}{text}"));
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        let d = c.decls.iter().find(|d| d.name == name).expect(name);
        let e = &c.decls.iter().find(|d| d.name == name).expect(name).errors[0];
        let entries = o["terms"].as_array().unwrap();
        let f = c.decls.iter().find(|d| d.name == "f").expect("f");
        let listed = o["terms"].as_array().expect(&words);
        let listed: Vec<String> = (o["terms"].as_array().expect("terms").iter())
        let listed: Vec<String> = (o["terms"].as_array().expect("terms").iter())
        let longest = nodes.max().expect("a term");
        let low = "abbrev pub c : Type 1\nc = Type 0\nabbrev pub a_b : Type 1\na_b = Type 0\nabbrev pub other : Type 1\nother = Type 0\n";
        let modules = &mut MemoryModules(Default::default());
        let mut listed = o["terms"].as_array().into_iter().flatten();
        let name = variable.into();
        let names = if signature.contains('φ') {
        let nodes = (d.errors[0].message.found().iter()).filter_map(|part| match part {
        let not_among = words.split_once(" is not among them").map(|it| it.0);
        let p = c.decls.iter().find(|d| d.name == "p").expect("p");
        let quoted = format!("`{}`", term["text"].as_str().unwrap());
        let said = binder.map(|x| format!("beneath `{x}`, `"));
        let shown = (listed.iter().find_map(|t| t.strip_prefix("Vc ℕ "))).expect(words);
        let sorts: Vec<&Value> = o["terms"]
        let src = text.to_string();
        let terms = texts_in_the_order_of(&words, &o);
        let text = term["text"].as_str().unwrap();
        line.starts_with("`c` is not in scope: add `ghost use { lib.Low using (c) }`, or add"),
        listed
        listed,
        listed,
        listed[listed.len() - 2],
        LONG = "suc (".repeat(60),
        long.starts_with("x : ℕ  (not in scope: what `(← get (suc (suc ")
        long.starts_with(given) && given.len() > crate::report::TERM_CAP - 4,
        o["imports"],
        o["imports"],
        o["imports"],
        o["terms"],
        o["terms"],
        o["terms"].as_array().expect("terms")[..2],
        o["terms"].as_array().map(|terms| &terms[..2]),
        o["terms"].as_array().map(|terms| &terms[..4]),
        Part::Import(import) => Some(format!(
        r.errors[0].related
        said.contains("hcom 0 1 x") && !said.contains("[cut"),
        shown.contains("(λ x. ◌>>=◌ (get 0) (λ x'. ret (two x x')))"),
        sorts,
        texts_in_the_order_of(&words, &o),
        texts_in_the_order_of(&words, &o),
        texts_in_the_order_of(&words, &o),
        texts_in_the_order_of(&words, &o),
        texts_in_the_order_of(&words, &o),
        texts_in_the_order_of(&words, &o),
        texts_in_the_order_of(&words, &o),
        texts_in_the_order_of(&words, &o)[..3],
        vec![
        vec![
        within,
        words.contains(
        words.contains(
        words.contains("(at type `T`)") && words.contains("`T` is not in scope here"),
        words.contains("`k` is not in scope here, so what is shown does not paste back as it stands: the text binds it as `_`, at ")
        words.contains("`Vec ℕ x`")
        words.contains("a well-typed family: beneath `x y`, `w y` has type `F (g n) y`"),
        words.contains("decided only once a metavariable"),
        words.contains("If so, add `from lib.Low use a_b`"),
        words.contains("on the face") && !words.contains("decided only once"),
        words.contains("the second component of this `vin`"),
        words.contains("this tube starts with `suc a` (at `0`), but the cap is `a` there"),
        words.contains("≟") && words.contains("had to wait for a metavariable"),
        words.ends_with("No listed congruence goes into `upd a`, `upd b`"),
        words.starts_with(
        words.starts_with(
        words.starts_with("`c` is not in scope: add `from lib.Low use c`, or add `c` to a list"),
        words.starts_with("cannot solve the index equation `x` = `suc y`: "),
        words.starts_with("computed as far as they go, the two indices are `plus n 0` (the constructor's) and `n` (the expected type's): "),
        words.starts_with("computed as far as they go, the two types ")
        words.starts_with("computed as far as they go, the two types are `P (suc (plus n 0))` (expected) and `P (suc n)` (found): expected type `F n`, but this has type `G n`"),
        words.starts_with("computed as far as they go, the two types are `Q {T = A1} c` (expected) and `Q {T = B1} c` (found): "),
        words.starts_with("computed as far as they go, the two types are `R A (suc (plus n 0))` (expected) and `R A (suc n)` (found): ")
        } else {
        })
        });
        };
    (e.words().into_owned(), o)
    (terms
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ).replace("Unit {0} →", &format!("Unit {{0}}{} →", ")".repeat(29))));
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    .collect()
    // ("Vec ℕ" is seven bytes, of which ℕ has three)
    // (a file's line that writes a short path: `crates/antt/tests/cli_imports.rs`, `an_advised_import_names_the_module_whole`)
    // (A side whose middle is left out is no term: the clause stays a string, and lists nothing.)
    // (A variable that only the computed sides show, and that the clause passes over, is told of as data. The words don't move.)
    // (a λ that the text writes binds its dimension, and nothing is said)
    // (as the report does: it must leave no key `terms` on an error that lists no term)
    // (Its body, which stands beneath the binder that the message names, as the kernel's terms beside it do.)
    // (one of the two is its own normal form, and is not computed)
    // (the advice taken: the refusal is the same, and nothing more is said)
    // (the field that `_` passes over has the name that its declaration gives it, which is none of the text's here)
    // (two that differ in an implicit argument alone)
    // (what is copied and not written, a composition's type, cuts no text that fits)
    // (where the formula already holds)
    // (words can stand where a term is not shown: they are cut as the term's print would be)
    // a block's lines are laid on one in the action's words, which is no text: the statement is not spelled out
    // A clause that binds fewer arguments than the function takes has a function for its body, and the sides stay functions of the rest.
    // A comparison that waited names its variables as the text at its place does: a tube's binder `i` keeps its name in the tube's body, where it hides the outer `i`, and a
    // a field that the pattern passes over: no text can write it
    // a front end's own spelling
    // a goal of a later statement has it too, so the advice says before which statement
    // a line that renames: the stand-in is given as it is printed
    // a name that a module has which a line names: in what was found
    // a name with a `_` takes a suffix like another
    // a refusal that advises none has no such key
    // a variable that no text can write gives way to an item of its name too, which is what the name means there
    // an operator that has the part `←` is shown in prefix form: `(← n)` would be read as a nested action
    // an unnamed variable is printed `x`, and gives way to the text's `x`
    // beside a variable `n` of the text's own, which keeps its name though it was bound first
    // beside a variable of that name it takes another
    // binder `x` keeps its name beside an unnamed variable, which is printed `x'`.
    // It is said too where a side is cut before it shows the binder.
    // Nothing is said where conversion went under no binder. Beside the global `x`, which one side alone shows, both prints give the binder another name, and it is said.
    // of an induction hypothesis that no pattern has named nothing is said
    // of two binders of one name the text writes the inner
    // superseded may have taken a spelling first.
    // the function is `t`: what its recursive call gives is shown as the call (docs/elaborator/matches/ §20.7a); the field that the pattern passes over goes by its declared name, `t`, told apart
    // the guess at a near name: in the advice. The name is as it is declared; only antt's line has antt's marks
    // the match binds `m` again
    // the record has no name: `x` is the level's and `x'` the text's, so it is `x''`
    // The vector's length is shown by `name` with primes, and is said not to be in scope. How many primes is not this test's to know: a binder of that name that a match has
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
    assert!(!listed.is_empty());
    assert!(!shown.contains('←'), "{shown}");
    assert!(!words.contains("beneath"), "{words}");
    assert!(!words.contains("hides here"), "{words}");
    assert!(!words.contains("m'"), "{words}");
    assert!(!words.contains("not in scope"), "{words}");
    assert!(!words.contains("not in scope"), "{words}");
    assert!(!words.contains("not in scope"), "{words}");
    assert!(!words.contains("not in scope"), "{words}");
    assert!(!words.contains('λ'), "{words}");
    assert!(cut[0].len() < crate::report::TERM_CAP, "{}", cut[0].len());
    assert!(entry.starts_with("«←» : "), "{entry}");
    assert!(g.errors.is_empty() && g.goals.is_empty(), "{:?}", g.errors);
    assert!(given.len() <= crate::report::TERM_CAP, "{}", given.len());
    assert!(goal("inside").context.iter().all(|e| !e.in_scope));
    assert!(listed("f", "T"), "{words}");
    assert!(listed("len", "n"), "{words}");
    assert!(listed.contains(&"T2 x''.car x'".to_string()), "{words}");
    assert!(listed.contains(&"Vc ℕ (suc m)".to_string()), "{words}");
    assert!(listed.contains(&"Vc ℕ k".to_string()), "{words}");
    assert!(listed.contains(&"Vc ℕ n".to_string()), "{words}");
    assert!(listed.contains(&"Vc ℕ n".to_string()), "{words}");
    assert!(listed.contains(&"Vc ℕ n".to_string()), "{words}");
    assert!(listed.iter().any(|t| t.starts_with("Vc ℕ a_b'")), "{words}");
    assert!(long.len() > crate::report::TERM_CAP);
    assert!(shown("i").contains("Q (suc (◌←◌ a b))"), "{}", shown("i"));
    assert!(shown("p").contains("Q (suc (←◌ n))"), "{}", shown("p"));
    assert!(shown.contains("Q (suc («←» n))"), "{shown}");
    assert!(words.contains("`n` is not in scope here"), "{words}");
    assert!(words.contains("`n` is not in scope here"), "{words}");
    assert!(words.contains("`t'` is not in scope here"), "{words}");
    assert!(words.contains("`x''` is not in scope here"), "{words}");
    assert!(words.contains("beneath `x`, `"), "{words}");
    assert!(words.contains("must agree where they overlap"), "{words}");
    assert!(words.contains("nor the list settles argument"), "{words}");
    assert!(words.contains("these faces do not cover"), "{words}");
    assert!(words.contains("this term is"), "{words}");
    assert!(words.contains("tubes must start at the cap"), "{words}");
    assert!(words.ends_with(&clipped), "{words}");
    assert!(words.ends_with(&clipped), "{words}");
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
    assert_eq!(&*not_shown.print(), "(not shown…");
    assert_eq!(clipped("abc", 3), "abc");
    assert_eq!(clipped("abcd", 3), "abc…");
    assert_eq!(clipped("aℕd", 3), "a…");
    assert_eq!(cut.len(), 1, "{}", terms.len());
    assert_eq!(cut.len(), 1, "{}", terms.len());
    assert_eq!(e.lines_spelling(0, &|_| None), e.lines(0));
    assert_eq!(imports(&c, "t"), [Import::of("lib.Low", "a_b")], "{words}");
    assert_eq!(imports(&c, "t"), [Import::of("lib.Low", "c")]);
    assert_eq!(not_in_scope(&c), ["k"], "{words}");
    assert_eq!(not_in_scope(&named), [""; 0], "{words}");
    assert_eq!(o, json!({}), "{words}");
    assert_eq!(o["terms"][0]["beneath"], "x y", "{o}");
    assert_eq!(o["terms"][0]["sort"], json!("formula"), "{words}");
    assert_eq!(o["terms"][0]["text"], "m", "{words}");
    assert_eq!(o["terms"][0]["text"], "Q {T = A1} c", "{words}");
    assert_eq!(o["terms"][0]["text"], "R A (suc (plus n 0))", "{words}");
    assert_eq!(o["terms"][1]["text"], "plus (plus m k) 0", "{words}");
    assert_eq!(o["terms"][1]["text"], "Q {T = B1} c", "{words}");
    assert_eq!(texts, ["Vec Bool n", "ℕ"], "{words}");
    assert_eq!(texts[texts.len() - 2..], ["upd a", "upd b"], "{words}");
    assert_eq!(texts_in_the_order_of(&words, &o), ["k ≡ 0"], "{words}");
    assert_eq!(told(&c, "t").1.get("imports"), None);
    const CLAUSES: &str = "t (mk2 zero y) zero (dt _ v) g = zero\nt (mk2 zero y) (suc k) (dt _ v) g = zero\nt (mk2 (suc a) y) zero (dt _ v) g = zero\n";
    const DATA: &str = "data S : Type 0 where\n  a b : S\n  seg : (n : ℕ) (i : 𝕀) → S [ i = 0 ↦ a | i = 1 ↦ a ]\n  \
    const IB: &str = "data IB (n : ℕ) : Type 0 where\n  ib : IB n\n  il : (i : 𝕀) → IB n [ i = 0 ↦ ib | i = 1 ↦ ib ]\n\n";
    const K: &str = "K : Bool → (c : Bool) → Id Bool c true → Bool\nK x c e = x\n\n";
    const PRE: &str = "abbrev plus : ℕ → ℕ → ℕ\nplus zero k = k\nplus (suc j) k = suc (plus j k)\n\n\
    const PRE: &str = "data Vc (A : Type 0) : ℕ → Type 0 where\n  nl : Vc A zero\n  cn : {n : ℕ} → A → Vc A n → Vc A (suc n)\n\n\
    const PRE: &str = "data Vc (A : Type 0) : ℕ → Type 0 where\n  nl : Vc A zero\n  cn : {n : ℕ} → A → Vc A n → Vc A (suc n)\n\n\
    crate::report::beneath_json(&mut o, &e.message, &e.related);
    for (clause, rest) in [
    for (name, built, beneath) in [
    for (name, most) in [("apart", 400), ("sought", 1_500)] {
    for (name, ty) in [
    for (outer, binder, at) in [
    for (signature, system) in [
    for (signature, system, listed, marked) in [
    for (text, beneath, face) in [
    for (text, binder) in [
    for (text, sides) in [
    for (words, o) in listed {
    for first in ["i = 0", "0 = i"] {
    for term in o["terms"].as_array().unwrap() {
    for term in terms {
    given_way(&words, &listed, "k");
    given_way(&words, &listed, "n");
    given_way(&words, &listed, "n");
    let (long, squeezed) = ("T-".repeat(150), "hcom 0 1 x [ i = 0 ↦ _. x ]");
    let (words, _) = late(
    let (words, _) = told(&c, "f");
    let (words, _) = told(&c, "g");
    let (words, _) = told(&c, "len");
    let (words, _) = told(&c, "refused");
    let (words, _) = told(&named, "f");
    let (words, listed) =
    let (words, listed) =
    let (words, listed) =
    let (words, listed) = late(
    let (words, listed) = late(
    let (words, listed) = late(
    let (words, listed) = late(
    let (words, listed) = late(
    let (words, listed) = late(
    let (words, listed) = late("t : DQ → ((x : ℕ) → ℕ) → ℕ\nt (dq _ v) g = App _ zero v g\n");
    let (words, listed) = late(&format!(
    let (words, o) = told(&c, "alike");
    let (words, o) = told(&c, "f");
    let (words, o) = told(&c, "f");
    let (words, o) = told(&c, "f");
    let (words, o) = told(&c, "f");
    let (words, o) = told(&c, "f");
    let (words, o) = told(&c, "far");
    let (words, o) = told(&c, "far");
    let (words, o) = told(&c, "g");
    let (words, o) = told(&c, "h");
    let (words, o) = told(&c, "half");
    let (words, o) = told(&c, "late");
    let (words, o) = told(&c, "long");
    let (words, o) = told(&c, "lw");
    let (words, o) = told(&c, "p");
    let (words, o) = told(&c, "p");
    let (words, o) = told(&c, "p");
    let (words, o) = told(&c, "q");
    let (words, o) = told(&c, "q");
    let (words, o) = told(&c, "r");
    let (words, o) = told(&c, "s");
    let (words, o) = told(&c, "sb");
    let (words, o) = told(&c, "short");
    let (words, o) = told(&c, "stuck");
    let (words, o) = told(&c, "t");
    let (words, o) = told(&c, "t");
    let (words, o) = told(&c, "t");
    let (words, o) = told(&c, "t");
    let (words, o) = told(&c, "t");
    let (words, o) = told(&c, "undet");
    let (words, o) = told(&c, "w");
    let at = w.errors[0].span;
    let begun = &listed[listed.len() - 2];
    let beneath = Some("(i : 𝕀)");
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
    let c = check("f : (n : ℕ) → Vec Bool n → Vec ℕ (suc n)\nf n v = v\n");
    let c = check("f : (n : ℕ) → Vec Bool n → Vec ℕ (suc n)\nf n v = v\n");
    let c = check("g : ℕ\ng = nowhere\n");
    let c = check("half : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → Bool\nhalf i = [ i = 0 ↦ true ]\n");
    let c = check("p : (i : 𝕀) → Bool [ i = 0 ↦ true | i = 1 ↦ true ]\np = λ i. false\n");
    let c = check("sb : (i : 𝕀) → (ℕ [ i = 0 ↦ zero ])\nsb i = suc zero\n");
    let c = check("t : (n : ℕ) (i : 𝕀) → ℕ\nt n i = hcom 0 1 (suc n) [ i = 0 ↦ _. n ]\n");
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!("h : {long}\nh = true\n"));
    let c = check(&text("?"));
    let c = check(&text("_"));
    let c = check(&text("let it : Q (suc («←» n)) = mk _ in it"));
    let c = check(text);
    let c = run("from lib.Low use other\nabbrev pub t : Type 1\nt = a◌b\n");
    let c = run("from lib.Low use other\nabbrev pub t : Type 1\nt = c\n");
    let c = run("from lib.Low use other\nabbrev pub t : Type 1\nt = c\n");
    let c = run("from lib.Low use other\nabbrev pub t : Type 1\nt = nothing-like-it\n");
    let c = run("use lib.Low as Q\nuse lib.Other as Q\nabbrev pub t : Type 1\nt = Q.c\n");
    let clipped = format!("goes into `{}…`, `upd b`", &long[..60]);
    let clipped = format!("goes into `{}…`, `upd b`", &long[..60]);
    let context = |name: &str| -> Vec<String> {
    let cut = format!(
    let cut: Vec<&str> = (terms.iter().filter(|t| t["cut"] == true))
    let cut: Vec<&Value> = terms.iter().filter(|t| t["cut"] == true).collect();
    let d = c.decls.iter().find(|d| d.name == "f").expect("f");
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let deep = format!("{}zero{}", "s (".repeat(1200), ")".repeat(1200));
    let e = &c.decls.iter().find(|d| d.name == "t").expect("t").errors[0];
    let e = c.stopped.as_ref().expect("the second line is refused");
    let e = d.errors.first().expect("an error");
    let entries = o["terms"].as_array().unwrap();
    let entry = crate::report::entry_text(&goal.context[0]);
    let fits = check(&format!(
    let g = c.decls.iter().find(|d| d.name == "g").expect("g");
    let given = cut[0]["text"].as_str().unwrap();
    let given_way = |words: &str, listed: &[String], name: &str| {
    let goal = &c.decls.iter().find(|d| d.name == "g").expect("g").goals[0];
    let goal = |name: &str| &c.decls.iter().find(|d| d.name == name).expect(name).goals[0];
    let imports = |c: &Checked, name: &str| -> Vec<Import> {
    let late = |text: &str| {
    let late = |text: &str| {
    let leaf = "a-leaf-".repeat(9);
    let line = crate::message::antt_syntax::message_spelling(&e.message, &theirs);
    let listed = o["terms"].as_array().expect(&words);
    let listed = o["terms"].as_array().expect(&words);
    let listed = |name: &str, variable: &str| {
    let listed: Vec<(&str, Option<&str>)> = (o["terms"].as_array().expect("terms").iter())
    let listed: Vec<(&str, Option<&str>)> = (o["terms"].as_array().expect("terms").iter())
    let listed: Vec<(&str, Option<&str>)> = (o["terms"].as_array().expect("terms").iter())
    let listed: Vec<(String, Value)> = antt_terms::with_large_stack(move |stack| {
    let long = &context("long")[0];
    let long = format!("{}at a{}", "at (upd (".repeat(700), "))".repeat(700));
    let long = format!("{}upd a{}", "upd (".repeat(19), ")".repeat(19));
    let long = format!("{}y{}", "far (".repeat(1200), ")".repeat(1200));
    let long = vec!["ℕ"; 3000].join(" → ");
    let many = format!("({squeezed}, ").repeat(28);
    let message = &d.errors.first().expect("an error").message;
    let mut from = 0;
    let mut from = 0;
    let mut o = json!({});
    let mut o = json!({});
    let mut texts = texts_in_the_order_of(&words, &o);
    let named = check(&text("k"));
    let not_in_scope = |c: &Checked| -> Vec<String> {
    let not_named = crate::elab::error::Related::NotInScope { name: "A".into() };
    let not_shown = crate::message::words("(not shown: too long)").clipped(10);
    let r = c.decls.iter().find(|d| d.name == "r").expect("r");
    let run = |text: &str| {
    let said = told(&fits, "w").0;
    let shown = format!("{:?}", goal("outside").goal);
    let shown = format!("{:?}", goal.goal);
    let shown = |name: &str| {
    let sorts: Vec<&Value> = o["terms"]
    let src = "data N : Type 0 where\n  z : N\n  s : N → N\n\ndbl : N → N\ndbl n = n\n\n\
    let src = format!("{HEAD}{text}");
    let terms = o["terms"].as_array().expect(&words);
    let terms = o["terms"].as_array().expect(&words);
    let terms = o["terms"].as_array().expect(words);
    let text = "abbrev Path : (A : Type 1) → A → A → Type 1\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
    let text = begun["text"].as_str().expect(&words);
    let text = |body: &str| {
    let text = |field: &str| {
    let texts = texts_in_the_order_of(&words, &o);
    let theirs = |part: &Part| match part {
    let tree = (0..11).fold(leaf.clone(), |t, _| format!("(two {t} {t})"));
    let w = c.decls.iter().find(|d| d.name == "w").expect("w");
    let within: Vec<&Value> = entries.iter().map(|t| &t["in"]).collect();
    terms_json(&mut o, &e.message);
    terms_json(&mut o, &e.message);
    texts.sort();
    use crate::message::antt_syntax::clipped;
    use crate::message::{Import, Part};
    }
    }
    }
    }
    }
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
  false true : Bool
  nil : Vec A zero
  suc : ℕ → ℕ
  zero : ℕ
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
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
+-zero (suc n) = ap suc (+-zero n)
+-zero zero = refl'
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The terms that an error's sentence quotes, as data in the report ([`crate::report::terms_json`]; s7 §7.2).
/// (A clipped term in a sentence: [`a_term_that_the_sentence_clips_is_listed_whole`].)
/// `elim`. (The metavariable is solved by the call.)
/// `rw` lists the type of an argument that neither the goal nor the list settles.
/// `λ n'. …`: it stands at the clause's body, where those variables are in scope.
/// A `vin` whose second component is not the equivalence applied to the first: the equation on its dimension is listed as one formula. The refusal stands at the second
/// A boundary that is refused at once lists the same three.
/// A comparison that had to wait can have been left beneath a binder that conversion itself went under, which no text binds where the refusal stands. Where the pair shows that
/// A comparison that had to wait names a variable as the text at its place writes it. A match can bind the clause's `m` again, and the kernel's context keeps the binder
/// A comparison that had to wait, and is refused at the declaration's end, lists its two sides (they were made into strings before they
/// A copy stops by the bytes of the names that it holds, and a tactic's refusal holds no more of a term than a report lists.
/// a goal shows can be read as another action. A refusal's legend says the same. A print that has the λ itself writes the same plain names.
/// A mismatch's two types are listed in the order in which the sentence has them, each as the sentence spells it.
/// A path constructor that stands unapplied where a path is wanted is η-expanded, and no text binds the dimension of which its refusal speaks. The refusal says so, and each listed
/// A path constructor's case in a function of more arguments is compiled to a function of those. Its refusal quotes the two sides at the clause's own variables, and not as
/// A place that `grw` did not go into is told by a reminder of at most 60 bytes, and is listed whole ([`crate::message::Part::Clipped`]).
/// A term past the cap is given from its beginning, and says that it is cut. (A constructor's misfit prints the expected type whole.)
/// A term that misses the boundary of its cubical subtype lists the face and the two values.
/// A term that the printer itself cut says so too, though it is under the cap. (A boundary's two values are printed up to 4 KiB.)
/// A tube that does not start at the cap is refused at its body, where its binder is free. The two terms that the refusal quotes stand at the binder's start, so the refusal names
/// A tube that does not start at the cap, and whose binder the text leaves unnamed: the face is listed as a formula, and the point at which the tube starts as a point. `{! 0 !}`
/// A variable called `←` is shown escaped, `«←»`. Bare at the head of a bracket, `(← n)`, it would be read as a nested action, or be refused as ambiguous.
/// A variable that the clause passes over is told of where only the type of a face's two values shows it, and is listed where only the data of a recursion's refusal show it.
/// An error whose sentence holds no term as data has no such key.
/// An import that a message advises is data: a part of the message with the module's whole path and the names as the module's table spells them, and an entry of the
/// being defined is a variable of the context where its clause is read: no binder of the text stands for it, and the text writes it by its own name.
/// binder the refusal says so, and the two terms have it.
/// component: the two terms that it quotes have that one's type, and not the `vin`'s, so that is where they can be pasted back.
/// context marks it as not in scope, and says which action gave it, on one line, without comments, cut if long, and what to write to name it. So nothing that
/// Faces that do not cover what they must: the formula that is to be covered and the branch that no face reaches are listed, and so is the branch in
/// How a reminder is cut: after at most so many bytes, at a character's boundary, with `…` only where something is left out; and words that stand for a term are cut alike.
/// is a bare variable is listed without the mark.
/// it: read back, so variable-first, however the text writes it.
/// More of the same. The printer gives the declaration's level parameters their names first, so a variable that no text can write is kept off those too. And a function that is
/// not say of one of them that it is out of scope as well.
/// not wait, and keeps off the names that the text writes.
/// One that is far longer than what is shown is printed only as far as its beginning, with its implicit arguments left out, and is listed as cut.
/// parses, but as a numeral. (With a name for the binder: [`a_tube_that_does_not_start_at_the_cap_names_its_binder`].)
/// reached the message).
/// report's `imports`. antt's own words are what they were. A front end whose files import otherwise spells the part its own way, in the one line and in the lines.
/// sketched, `[φ] → …`.
/// So does a boundary that was decided late: the face, the value that was found on it, and the one that the type requires there.
/// So what a goal shows of it can be written back.
/// string on its way into the message.)
/// term, the face too, has the binder: `λ (i : 𝕀). …` can be pasted at the place where `i = 0` names nothing.
/// that it superseded: that one gives way, and the living `m` keeps its name. A variable that no text there can write is said not to be in scope, as in a refusal that did
/// the advice. Each says that it is a formula.
/// the binder, `j = 0`, and lists that as a formula: on that face the terms can be pasted at the place. A binder that the text leaves
/// The clause compiler's refusals list the type that they quote of the matched argument.
/// the clause leaves as `_`, which a computed side shows as `k`, it says that the text binds it so, and where. With a name written
/// The first error of `name`: its words, and what [`terms_json`] and then [`crate::report::beneath_json`] write for it.
/// The kernel's words mention `y`, a binder that the kernel went under by itself. It is found in the motive, so the terms are listed beneath it too.
/// The other wordings of that refusal: each lists the formula that is to be covered wherever it quotes it, in the sketch of the expected type and in the advice too. A cofibration that
/// The terms of one error share a bound: what is past it is listed, empty, and says that it is cut. A cut falls between two characters.
/// The texts of `o`'s terms, after a check that the sentence `words` quotes each between backticks, in their order; or as the formula of a partial type that is
/// The two sides of an index equation that a case cannot solve are listed first, the constructor's side before the matched argument's, as the sentence has them.
/// The η-expansion can bind more than the cube whose face fails: fields before it, and every dimension of a square. The refusal names them all, a field by its name alone, and does
/// there nothing is said.
/// they were.
/// Two faces of a system that disagree where they overlap: the overlap, the earlier face and the two values are listed. A formula is listed as the sentence has
/// Under each step limit at which a boundary's refusal is found, it lists its face and its two values.
/// unnamed has no name to give, and the body cannot mention it.
/// What a nested action `(← t)` of a `do` statement gave is shown by a plain name that nothing in scope has. Inside the statement a goal's
/// What a tactic built and the kernel refused is listed: `rw`'s motive, `simp`'s line of types. (Each was made into a
/// Where a path constructor's case is held against its boundary, the refusal goes by the clause's own names. So nothing is said of a variable that the clause names, `m`; and of a field that
/// Where faces disagree at once, a value that holds a stuck eliminator is shown, and listed, as the call that was read, and not as a raw
/// Where the clause in front of a refusal quotes what its two sides compute to whole, those two are listed too, before the sentence's own, and the words are as
abbrev +-zero : (n : ℕ) → n + zero ≡ n
abbrev ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
abbrev refl' {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
ap f p = λ i. f (p i)
const HEAD: &str = "\
const PATHS: &str = "\
data Bool : Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data ℕ : Type 0 where
fn a_boundary_that_is_refused_at_once_lists_its_face_and_its_two_values() {
fn a_boundary_that_was_decided_late_lists_its_face_and_its_two_values() {
fn a_boundarys_refusal_lists_its_terms_under_any_limit() {
fn a_clipped_part_is_spelled_up_to_its_bound() {
fn a_comparison_that_waited_lists_its_two_sides() {
fn a_compiled_cases_refusal_quotes_its_sides_at_the_clauses_own_arguments() {
fn a_face_that_disagrees_shows_a_stuck_eliminator_as_the_call_that_was_read() {
fn a_long_term_is_given_from_its_beginning_and_says_that_it_is_cut() {
fn a_pair_that_waited_beneath_a_binder_of_conversions_own_says_so() {
fn a_pair_that_waited_keeps_off_the_levels_names_and_writes_the_function_in_hand_by_its_name() {
fn a_pair_that_waited_names_its_variables_as_the_text_at_its_place_does() {
fn a_pattern_of_the_wrong_type_lists_the_arguments_type() {
fn a_refusal_of_an_eta_expanded_path_constructor_says_beneath_which_dimension_it_stands() {
fn a_refusal_of_an_eta_expansion_names_all_that_the_expansion_binds() {
fn a_term_of_long_names_is_copied_no_further_than_it_is_shown() {
fn a_term_that_misses_its_subtypes_boundary_lists_its_face_and_its_two_values() {
fn a_term_that_the_printer_cut_says_so() {
fn a_term_that_the_sentence_clips_is_listed_whole() {
fn a_tube_that_does_not_start_at_the_cap_names_its_binder() {
fn a_tube_that_misses_its_cap_lists_its_face_as_a_formula_and_its_start_as_a_point() {
fn a_variable_called_like_the_arrow_is_shown_escaped() {
fn a_variable_that_only_a_faces_type_or_a_recursions_data_show_is_not_in_scope() {
fn a_very_long_term_that_the_sentence_clips_is_only_begun() {
fn a_vin_whose_premise_fails_lists_the_equation_on_its_dimension() {
fn an_error_that_quotes_no_term_has_no_such_key() {
fn an_import_that_is_advised_is_data() {
fn check(text: &str) -> Checked {
fn each_wording_of_faces_that_do_not_cover_lists_its_formulas() {
fn faces_that_disagree_list_their_formulas_and_their_two_values() {
fn faces_that_do_not_cover_list_the_formula_and_the_branch_that_is_bare() {
fn in_a_compiled_case_a_computed_side_tells_of_the_field_that_the_clause_leaves_as_a_blank() {
fn rw_lists_the_type_of_an_argument_that_nothing_settles() {
fn terms_are_listed_beneath_a_binder_that_the_kernel_went_under() {
fn texts_in_the_order_of(words: &str, o: &Value) -> Vec<String> {
fn the_sides_of_an_index_equation_that_is_not_solved_are_listed() {
fn the_terms_of_a_sentence_are_listed_in_its_order_and_in_its_words() {
fn the_terms_of_one_error_share_a_bound() {
fn told(c: &Checked, name: &str) -> (String, Value) {
fn what_a_nested_action_gave_is_shown_by_a_name_that_no_text_binds() {
fn what_a_tactic_built_and_the_kernel_refused_is_listed() {
fn what_the_two_sides_compute_to_is_listed_where_it_is_quoted_whole() {
infix 4 ◌≡◌
infixl 6 ◌+◌
refl' {a = a} = λ _. a
suc m + n = suc (m + n)
use crate::report::terms_json;
use crate::session::{CheckOptions, Checked, MemoryModules, check_with};
use serde_json::{Value, json};
zero + n = n
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
