

















































































































































































































































































































































































































































                        " | "
                        ""
                        (proposed.iter().map(|p| format!("{p} ↦ aa"))).collect();
                        .iter()
                        .map(|p| format!("{indent}{}\n", p.replace('…', "aa"))))
                    "a-chain",
                    "a-fields-argument",
                    "a-parameter",
                    "an-argument",
                    "an-index",
                    "bound",
                    "bound-short",
                    "later",
                    "then-none",
                    "under-a-λ",
                    "{}: {:?} {:?}",
                    "{}: {:?} {:?}",
                    (proposed
                    ..CheckOptions::on(stack)
                    .collect()
                    .collect();
                    .collect();
                    .expect("a first part")
                    .filter_map(|o| o.note.clone())
                    .flat_map(|o| o.decided_by.iter().map(|e| e.edit.clone()))
                    .iter()
                    .next()
                    .obligations
                    .split("  (computed")
                    .to_string()
                    cache: Some(Cache { dir, threads: 0 }),
                    d.errors,
                    d.errors,
                    d.name,
                    d.name,
                    d.obligations
                    d.obligations
                    d.status,
                    d.status,
                    format!("{bar}{}", cases.join(" | "))
                    let bar = if before.trim_end().ends_with('[') {
                    let cases: Vec<String> =
                    let indent = if *name == "outer" { "    " } else { "" };
                    panic!("one probe: {:?}", d.goals)
                    panic!("{name}: {said}")
                    Status::Admitted,
                    Status::Admitted,
                    } else {
                    };
                "\nback{k} : {telescope} → ({result}) → {shown}\nback{k} {binders} it = it\n"
                "a-face-filled-in",
                "a-record-literal",
                "cov (free kept (nay _)) = …",
                "cov (own _ (nay _)) = …",
                "cov (pre _ (nay _)) = …",
                "hides",
                "id = λ {X}. 0; comp = λ {X} {Y} {Z} f g. f}",
                "kept-and-filled-in",
                "P (h (λ C X f. C.comp {X = X} {Y = X} {Z = X} f f))",
                "with-an-explicit-argument",
                "{leaf}: {said}"
                "{n : ℕ} → (a : P n) → {n' : ℕ} → P n' → Path (P n) a a",
                "{name}: {:?}",
                "{name}: {all}"
                && said.contains("`(hl' : Tg (suc m)) → G2 0 (g1 hl')`"),
                (false, _) => String::new(),
                (format!("{front} → "), rest)
                (format!("{front} → "), rest)
                (format!("{telescope} → "), result)
                (true, false) => {
                (true, true) => {
                );
                );
                .find(|line| line.starts_with("f (mk "))
                .map(str::to_string),
                .starts_with("`{ -B}`: the signature has no implicit `-B` at this position"),
                .to_string()
                .trim()
                .unwrap_or_else(|| panic!("{leaf}: {said}"));
                .unwrap_or_else(|| panic!("{name}: {:?}", d.errors));
                [
                ]
                all.contains("C.comp {X = A} {Y = A} {Z = A} f f"),
                all[0].clone()
                assert!(c.stopped.is_none(), "{:?}", c.stopped);
                assert_eq!(
                assert_eq!(
                assert_eq!(all.len(), 1, "{name}: {:?}", d.obligations);
                assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
                assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
                assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
                assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
                clause.clone()
                con != word || proposed == format!("f (mk _ {constructor}) = …"),
                f.errors.first().map(|e| e.words().into_owned())
                format!("({op} X X {a})"),
                format!("({op} X {a} X)"),
                format!("({op} {a} X X)"),
                format!("f (mk _ yea) = let {word} : Tw = yea in {word}\n"),
                format!("h (mk {suc_group} t) = …")
                format!("k {suc_group} t = …"),
                format!("lib.Low.{con}"),
                format!("record {{fst = {LITERAL}; snd = n}}"),
                format!("z ≔ record {{fst = {LITERAL}; snd = n}} : With"),
                goal(c, name)
                goal(c, name).0.contains(&shown),
                held.expect("the holder's line").ty.to_string()
                let (context, _) = goal(c, &format!("g{k}"));
                let (context, _) = goal(c, &name);
                let (front, rest) = ty.split_once(" → ").expect("a telescope");
                let (front, rest) = ty.split_once(" → ").expect("a telescope");
                let [clause] = &super::told_to_write_whole(&said)[..] else {
                let [probe] = &probes[..] else {
                let all: Vec<String> = (d.obligations.iter())
                let c = check_with(&text, "lib.App", &mut files, options);
                let d = c.decls.iter().find(|d| d.name == "g").expect("g");
                let d = c.decls.iter().find(|d| d.name == "l").expect("l");
                let d = c.decls.iter().find(|d| d.name == name).expect("declared");
                let d = c.decls.iter().find(|d| d.name == name).expect(name);
                let d = c.decls.iter().find(|d| d.name == name).expect(name);
                let f = c.decls.iter().find(|d| d.name == "f").expect("f");
                let held = (d.auxiliary.iter()).find(|a| a.name.ends_with(".@unfolding"));
                let line = lines.find_map(|line| line.strip_prefix("u : "));
                let line = lines.find_map(|line| line.strip_prefix("u : "));
                let mut files = MemoryModules([("lib.Low".to_string(), low)].into_iter().collect());
                let mut lines = context.lines().map(str::trim);
                let mut lines = context.lines().map(str::trim);
                let name = format!("g{k}");
                let notes: Vec<String> = d
                let options = CheckOptions {
                let probes: Vec<_> = d.goals.iter().filter_map(|g| g.probe.clone()).collect();
                let said = d.errors[0].words();
                line.expect("u's line").to_string()
                line.expect("u's line").to_string()
                notes.join("\n")
                probe.fits
                shown
                trees.extend(below.iter().map(|b| format!("({op} {a} {b})")));
                trees.extend(below.iter().map(|b| format!("({op} {a} {b})")));
                trees.push(format!("({op} X X {a})"));
                trees.push(format!("({op} X {a} X)"));
                trees.push(format!("({op} {a} X X)"));
                }
                }
                };
                };
                };
             pub data Q : Tw → Type 0 where\n  q : (t : Tw) → Q t\n"
            !printed.contains('_'),
            !said("no-update").contains("record y"),
            "
            "
            "
            "
            " ]\n",
            " ]\n",
            " ]\n",
            " ]\n",
            " ]\n",
            " ]\n",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "(((◌≈◌ X X) × (◌≈◌ X X)) → X)",
            "((i : 𝕀) → ℕ [ i = 0 ↦ a ]) → ℕ",
            "((x : X) × (◌≈◌ (R x) X))",
            "((◌≈◌ X X) × (x : X) × (R x))",
            "([ 0 = 0 ] → ℕ) → (ℕ [ 0 = 0 ↦ a ]) → ℕ",
            "([ i = 0 ∨ i = 1 ] → [ i = 0 ↦ Fin l.told.0 | i = 1 ↦ Fin l.told.0 ]) → ℕ",
            "(a : A) (P : (A → Type 0) → Type 0)",
            "(a : A) (◌≤◌ : A → A → Type 0)",
            "(a : M) → Same (a ∙ a) (a ▹ a)",
            "(a : M) → Same (◌*◌ a) (◌*◌ a)",
            "(a : M) → Same (𝓜.mul (𝓜.mul a a) 𝓜.one) a",
            "(a : M) → Same (𝓣.right.mul a a) 𝓣.right.one",
            "(A : Type (ℓ ⊔ κ)) → Two {ℓ, κ} A",
            "(A : Type 0) (c : (b : A) → Contr (Fib A A (λ a. idf a) b)) (i : 𝕀)",
            "(A : Type ℓ) (f : A → A) (a : A) (i : 𝕀) → At' {f = f} (glue a i)",
            "(A : Type ℓ) (u : ULift {ℓ, κ} A) → Down u",
            "(a : ℕ) (i : 𝕀) → On (const a i)",
            "(a : ℕ) (r : Ring) (i : 𝕀) → Over a a (elim r as (λ x. Line a a → Type 0) [ pt ↦ λ q. On (keep (q i)) | around j ↦ λ q. On (keep (q i)) ])",
            "(a : ℕ) (s : Between (const a) (const a)) (i j : 𝕀) → On (s i j)",
            "(a : ℕ) (s : Lines a) (k : 𝕀) → (i : 𝕀) → (Line (s i k) a → ℕ) [ i = 0 ↦ λ p. keep (p k) | i = 1 ↦ λ p. keep (p k) ]",
            "(a : ℕ) (s : Lines a) → (i : 𝕀) → ((j : 𝕀) → On (keep (s i j)) [ ]) [ ]",
            "(a : ℕ) (v : Steps a) (i : 𝕀) → On (elim v as (λ n x. ℕ) [ stop ↦ a | step n p u ↦ keep (p i) ])",
            "(a : ℕ) → ((i : 𝕀) → ℕ [ i = 0 ↦ a ]) → ℕ",
            "(a : ℕ) → ([ ∀ i. 0 = 0 ] → ℕ) → (ℕ [ ∀ i. 0 = 0 ↦ a ]) → ℕ",
            "(a : ℕ) → (F : 𝔽 → Type 0) → F (∀ i. 0 = 1) → F (∀ i. 0 = 0)",
            "(a : ℕ) → (F : 𝕀 → Type 0) (x : F 0) (y : F 1) → ((i : 𝕀) → F i [ i = 0 ↦ x | i = 1 ↦ y ]) → ℕ",
            "(a : ℕ) → (i : 𝕀) (F : (ℕ [ i = 0 ↦ a ]) → Type 0) → F a",
            "(a : ℕ) → (i : 𝕀) (p : 𝕀 → ℕ) → Same {A = ℕ} (hcom 0 1 (p 0) [ i = 0 ↦ j. p 0 ]) a",
            "(a : ℕ) → (i : 𝕀) (s : ℕ [ i = 0 ↦ a ]) → Same {A = ℕ} s a",
            "(a : ℕ) → (i : 𝕀) (u : [ i = 0 ] → ℕ) → (ℕ [ i = 0 ↦ u ]) → ℕ",
            "(a : ℕ) → (i : 𝕀) (y z : ℕ) → Same {A = ℕ} ((i ⊕ y) + z) a",
            "(a : ℕ) → (i : 𝕀) → (ℕ [ i = 0 ↦ a ])",
            "(a : ℕ) → (i : 𝕀) → (ℕ → ℕ) [ i = 0 ↦ λ x. a ]",
            "(a : ℕ) → (i : 𝕀) → ℕ [ i = 0 ↦ a ]",
            "(a : ℕ) → (i j : 𝕀) → (ℕ [ i = 0 ↦ a | j = 0 ↦ a ]) → ℕ",
            "(a : ℕ) → (i j : 𝕀) → (ℕ [ i = 0 ↦ a | j = 0 ↦ a | j = 1 ↦ a ]) → ℕ",
            "(a : ℕ) → (i j : 𝕀) → ℕ [ i = 0 ↦ a | j = 1 ↦ a ]",
            "(a : ℕ) → (j : 𝕀) → (i : 𝕀) → ℕ [ i = 0 ↦ a ]",
            "(a : ℕ) → (x y z : ℕ) → Same {A = ℕ} ((x + y) ⊞ z) a",
            "(a : ℕ) → (φ : 𝔽) → ([ φ ] → ℕ) → ℕ",
            "(a : ℕ) → OnFamily {a = a} (λ i x. a)",
            "(a : ℕ) → OnLine {a = a} {b = a} (λ i. a)",
            "(a : ℕ) → OnLines {a = a} (λ x i. a)",
            "(a : ℕ) → OnSquare {a = a} (λ i j. a)",
            "(a : ℕ) → Same {A = ℕ} (hcom 0 1 a [ ]) a",
            "(A B : Type 0) (e : Eqv A B) (i : 𝕀) (v : V i A B e)",
            "(a b : ℕ) (i : 𝕀) → (j : 𝕀) → ((Line a b → ℕ) × ℕ) [ j = 0 ↦ (λ p. keep (p i), a) | j = 1 ↦ (λ p. keep (p i), a) ]",
            "(a b : ℕ) (i : 𝕀) → (j : 𝕀) → (Line a b → ℕ) [ j = 0 ↦ λ p. keep (p i) | j = 1 ↦ λ p. keep (p i) ]",
            "(a b : ℕ) (i : 𝕀) → (p : Line a b) → On (p i)",
            "(a b : ℕ) (i : 𝕀) → Fams a b (record { fam = λ p. On (keep (p i)) })",
            "(a b : ℕ) (i : 𝕀) → Over a b (λ p. On (keep (p i)))",
            "(a b : ℕ) (i : 𝕀) → Over a b (λ p. On (p i))",
            "(a b : ℕ) (i : 𝕀) → Pairs a b (λ p. On (keep (p i)), λ q. On (keep (q i)))",
            "(a b : ℕ) (i : 𝕀) → Two a b (λ p q. Same (p i) (q i))",
            "(a b : ℕ) (l : Line a b) (i : 𝕀) → Any (λ p. On (keep (p i))) l",
            "(a b : ℕ) (l : Line a b) (i : 𝕀) → AnyFirst l (λ p. On (keep (p i)))",
            "(a b : ℕ) (p : Line a b) (i : 𝕀) → On (p i)",
            "(a b : ℕ) (p : Line a b) → OnLine (λ i. p i)",
            "(a b : ℕ) (v : Ways a b) (i : 𝕀) → elim v as (λ x. Type 0) [ w0 ↦ ℕ | w1 p ↦ Over (keep (p i)) b (λ q. On (keep (q i))) | w2 f u ↦ ℕ ]",
            "(a b : ℕ) (v : Ways a b) (i : 𝕀) → On (elim v as (λ x. ℕ) [ w0 ↦ a | w1 p ↦ keep (p i) | w2 f (u → h) ↦ keep (f h i) ])",
            "(a b : ℕ) (v : Ways a b) (i : 𝕀) → Over a b (elim v as (λ x. Line a b → Type 0) [ w0 ↦ λ q. On (keep (q i)) | w1 p ↦ λ q. On (keep (q i)) | w2 f u ↦ λ q. On (keep (q i)) ])",
            "(a b : ℕ) → (if a then b + a else b) ≈ b",
            "(a b : ℕ) → Dim a b (λ j p. On (keep (p j)))",
            "(a b c : A)",
            "(a ⊔ b ⊔ c) ≤ (a ⊔ (b ⊔ c))",
            "(b : Two) (m : ℕ) → (if b then 1 else (if b then 2 else 0)) ≈ m",
            "(b : Two) → Along {A = ℕ} (λ i. if b then 1 else 0)",
            "(b : Two) → Fin (if b then 1 else 0)",
            "(b : Two) → ◌≈◌ {A = ℕ} 1 (if b then 1 else 0)",
            "(B : ℕ → Type ℓ) (b : B zero) → Holds (Over (λ k. B zero) b)",
            "(C : Cat) (A : (the-cat zero C).Ob) (f : (the-cat zero C).Hom A A) → Same ((the-cat zero C).comp f f) f → ℕ",
            "(C : Cat) (A : (the-cat zero C).Ob) (f : (the-cat zero C).Hom A A) → Same ((the-cat zero C).comp f f) f",
            "(C : Cat) (A : (tom C).Ob) (f : (tom C).Hom A A) → Same ((tom C).comp f f) f",
            "(C : Cat) (A : C.Ob) → Same (C.id {X = A}) C.id",
            "(C : Cat) (A B D : C.Ob) (f : C.Hom A B) (g : C.Hom B D) → Same (C.comp f g) (C.comp f g)",
            "(C : Cat) (D : Tac) (A : C.Ob) (f : C.Hom A A) (n : ℕ) → Same (C.comp f f) (D.comp {P = C.Hom A A} f n)",
            "(C : Cat) → (A : (the-cat 0 C).Ob) → (f : (the-cat 0 C).Hom A A) → Same ((the-cat 0 C).comp {X = A} {Y = A} {Z = A} f f) f → ℕ",
            "(C : Cat) → (A : C.Ob) → (f : C.Hom A A) → Same (C.comp {X = A} {Y = A} {Z = A} f f) f",
            "(f : A → A) (a : A) (i : 𝕀) → OnG {f = f} (gp a i)",
            "(f : A → A) (a : A) (i : 𝕀) → OnL {ℓ} {f = f} (lp a i)",
            "(f : A → A) (a : A) (i : 𝕀) → OnS {f = f} (sp a i)",
            "(F : Fam) (n : ℕ) (A : (F.at n).Ob) (f : (F.at n).Hom A A) → Same ((F.at n).comp f f) f",
            "(F : 𝔽 → Type 0) → F (0 = 1) → F (0 = 0)",
            "(F : 𝕀 → Type 0) → (x : F 0) → (y : F 1) → ((i : 𝕀) → F i [ i = 0 ↦ x | i = 1 ↦ y ]) → ℕ",
            "(H : ℕ → ℕ → Type 0) (C : Overℕ H) (n : ℕ) (f : H n n) → Same (C.then f f) f",
            "(H : ℕ → ℕ → Type 0) (C : Overℕ' H) (n : ℕ) (f : H n n) → Same (C.then f f) f",
            "(i : 𝕀) → ((j : 𝕀) → On (keep (s i j)) [ ]) [ ]",
            "(i : 𝕀) → (F : (ℕ [ i = 0 ↦ a ]) → Type 0) → F a",
            "(i : 𝕀) → (j : 𝕀) → (ℕ [ i = 0 ↦ a | j = 0 ↦ a ]) → ℕ",
            "(i : 𝕀) → (j : 𝕀) → (ℕ [ i = 0 ↦ a | j = 0 ↦ a | j = 1 ↦ a ]) → ℕ",
            "(i : 𝕀) → (Line (s i k) a → ℕ) [ i = 0 ↦ λ p. keep (p k) | i = 1 ↦ λ p. keep (p k) ]",
            "(i : 𝕀) → (p : 𝕀 → ℕ) → Same (hcom 0 1 (p 0) [ i = 0 ↦ j. p 0 ]) a",
            "(i : 𝕀) → (s : ℕ [ i = 0 ↦ a ]) → Same s a",
            "(i : 𝕀) → (u : [ i = 0 ] → ℕ) → (ℕ [ i = 0 ↦ u ]) → ℕ",
            "(i : 𝕀) → (y : ℕ) → (z : ℕ) → Same ((i ⊕ y) + z) a",
            "(i : 𝕀) → (ℕ [ i = 0 ↦ a ])",
            "(i : 𝕀) → (ℕ → ℕ) [ i = 0 ↦ λ x. a ]",
            "(i : 𝕀) → Along {ℓ} (ring i)",
            "(i : 𝕀) → ℕ [ i = 0 ↦ a ]",
            "(i j : 𝕀) → ℕ [ i = 0 ↦ a | j = 1 ↦ a ]",
            "(if a then b + a else b) ≈ b",
            "(if b then 1 else (if b then 2 else 0)) ≈ m",
            "(j : 𝕀) → Holds (Here (stay (λ k. zero) j))",
            "(K : Far12) (A : K.Ob) (f : K.Hom A A) → Same (K.comp f f) f",
            "(K : Kitten) (A : K.Ob) (f : K.Hom A A) → Same (K.comp f f) f",
            "(K : Kitty) (A : K.Ob) (f : K.Hom A A) → Same (K.comp f f) f → ℕ",
            "(K : Kitty) (A : K.Ob) (f : K.Hom A A) → Same (K.comp f f) f",
            "(K : Kitty) → (A : K.Ob) → (f : K.Hom A A) → Same (K.comp {X = A} {Y = A} {Z = A} f f) f → ℕ",
            "(K : Kitty) → (A : K.Ob) → (f : K.Hom A A) → Same (K.comp {X = A} {Y = A} {Z = A} f f) f",
            "(k : ℕ) (ys : List (ℕ → ℕ)) → H7 {A = ℕ → ℕ} k (λ n. n) ys",
            "(k : ℕ) → At (λ _. ℕ) {a = zero} k × At (λ _. ℕ) {a = suc zero} k",
            "(k : ℕ) → at (λ _. ℕ) {a = zero} k ≡ at (λ _. ℕ) {a = suc zero} k",
            "(k : ℕ) → H {A = ℕ} k [] × H {A = ℕ → ℕ} k []",
            "(k : ℕ) → H12 {a = zero} k tg × H12 {a = suc zero} k tg",
            "(k : ℕ) → H13 {a = zero} {b = zero} k tg tg × H13 {a = zero} {b = suc zero} k tg tg",
            "(k : ℕ) → H2 {n = zero} k tg × H2 {n = suc zero} k tg",
            "(k : ℕ) → H3 {R = record { car = ℕ; pnt = zero }} k tr × H3 {R = record { car = ℕ; pnt = suc zero }} k tr",
            "(k : ℕ) → item {n = zero} k tg × item {n = suc zero} k tg",
            "(k : ℕ) → ◌≈◌ {A = Under k} under under",
            "(l : Late) (i : 𝕀) → ([ i = 0 ∨ i = 1 ] → Fin l.told.0) → ℕ",
            "(m : ℕ) → (p : m ≈ m) → (m ≈ m) × (m ≈ m)",
            "(m n : ℕ) → (m + suc n) ≈ suc (m + n)",
            "(m n k : ℕ) → (m + (n + k)) ≈ m",
            "(n : ℕ) (l : List R) → Any {A = R} (λ w. Same (record w { a = n }) w) l",
            "(n : ℕ) (x : ByCases {ℓ} n) → InByCases {ℓ} n x",
            "(O : Type 0) (H : O → O → Type 0) (C : Over O H) (A : O) (f : H A A) → Same (C.then f (C.unit {X = A})) f",
            "(O : Type 0) (H : O → O → Type 0) (C : Within O H) (A : O) (f : H A A) → Same (C.join f f) f",
            "(p : (i : 𝕀) → ℕ [ i = 0 ↦ zero ]) → H8 {a = zero} p tg × H8 {a = suc zero} p tg",
            "(p : Line a b) → On (p i)",
            "(p : Picks) (x y : ℕ) → Same (p.pick x y) x",
            "(P : ℕ → Type 0) (x : P zero) → At P x",
            "(Q : ℕ → Type 0) (S : Type 0) (l : List ℕ) → Fold {A = ℕ} {B = Type 0} (λ y h. Q y × h) S l",
            "(r : Holds zero) (n : ℕ) → Same (r.held n) n",
            "(r : Par Cat) (A : r.val.Ob) → Same (r.val.id {X = A}) r.val.id",
            "(S : Type 0 × ℕ) (l : List ℕ) → Fold {A = ℕ} {B = Type 0 × ℕ} (λ y h. elim y [ zero ↦ h | suc k ↦ (h.0, k) ]) S l",
            "(t : Tag zero) (x : ℕ) → Of {n = zero} (x, x) t",
            "(T : Twin) (A : T.snd.Ob) (f : T.snd.Hom A A) → Same (T.snd.comp f f) f",
            "(T : Two) (A : T.snd.Ob) (f : T.snd.Hom A A) → Same (T.snd.comp f f) f",
            "(v : Vec zero) → H5 {n = zero} v tg × H5 {n = suc zero} v tg",
            "(x : Drops {ℓ} ℕ) → InDrops {ℓ} x",
            "(x : Joined {κ, ℓ}) → InJoined {κ, ℓ} x",
            "(x : Keep {κ, ℓ}) (y : Keep {ℓ, κ}) → Crossed {κ, ℓ} x y",
            "(x : Keep {κ, ℓ}) → InKeep {κ, ℓ} x",
            "(x : scratch.T.ℕ) → scratch.T.Same scratch.T.ℕ x x → scratch.T.ℕ"
            "(x : Sig ℕ (λ _. Tag 1)) → Each {n = 1} {m = 1} x x",
            "(x : Vec (suc (suc zero))) (y : Vec (suc zero)) → H10 {n = suc zero} x (λ m. m) y",
            "(x : ℕ) → (y : ℕ) → (z : ℕ) → Same ((x + y) ⊞ z) a",
            "(x : ℕ) → Same [] (cons zero (cons x []))",
            "(x : ℕ) → Same x x → ℕ"
            "(X × (◌≈◌ X (X × X)))",
            "(xs : List (ℕ → ℕ)) → K2 {A = ℕ → ℕ} {z = λ n. n} xs pt2",
            "(xs : List ℕ) (z : ℕ) (p : Pt2 ℕ z) → K2 xs p",
            "(α : Type κ) (a : α) (s : Set {κ, ℓ} α) → ◌∈◌ {κ, ℓ} a s",
            "(φ : 𝔽) → ([ φ ] → ℕ) → ℕ",
            "(◌⊎◌ X ((◌≈◌ X X) × (◌≈◌ X X)))",
            "(𝓝 : Mag M) (a : M) → Same (𝓝.mul a a) 𝓝.one",
            "\n  back{k} : {telescope} → ({result}) → {shown}\n  back{k} {binders} it = it\n"
            "\n  back{k} {levels} : {telescope} → {result} → {shown}\n  back{k} {binders} it = it\n"
            "\nabbrev back{k} : {binders} → Type 0\nback{k} c x y = {printed}\n"
            "\nabbrev back{k} : {binders} → Type 0\nback{k} {pats} = {printed}\n"
            "\nabbrev back{k} : {binders}{arrow}Type 0\nback{k} {pats} = {printed}\n"
            "\nback{k} {levels} : {telescope} → ({result}) → {shown}\nback{k} {binders} it = it\n"
            "\nback{k} {levels} : {telescope} → {result} → {shown}\nback{k} {binders} it = it\n"
            "\nback{k} {levels} : {telescope}{result} → {shown}\nback{k} {binders} it = it\n"
            "\nback{k} {{ℓ}} : {telescope} → {result} → {shown}\nback{k} {binders} it = it\n"
            "\nback{k} {{ℓ}} : {telescope} → {result} → {shown}\nback{k} {binders} it = it\n"
            "\nrecord D{k} : Type 1 where\n  before : D{below}\n\nrecord E{k} : Type 1 where\n  at : ℕ → E{below}\n"
            "a b c",
            "A B e i v",
            "a b i",
            "a b i",
            "a b i",
            "a b i",
            "a b i",
            "a b i",
            "a b i",
            "a b i",
            "a b l i",
            "a b l i",
            "a b p i",
            "a b p",
            "a b v i",
            "a b v i",
            "a b v i",
            "a b",
            "a b",
            "A c i",
            "A f a i",
            "a i",
            "a i",
            "a P",
            "a r i",
            "a s i j",
            "a s k",
            "a s",
            "a s",
            "A u",
            "a v i",
            "a ∈ s",
            "a ⊔ b ⊔ c ≤ a ⊔ (b ⊔ c)",
            "a ◌≤◌",
            "A",
            "a",
            "a",
            "a",
            "a",
            "a",
            "a",
            "a",
            "a",
            "a",
            "a.asks (λ C X. C.id {X = X})",
            "Along {A = ℕ} (λ (i : 𝕀). if b then 1 else 0)",
            "Along {ℓ} (ring i)",
            "Any (λ p. On (keep (p i))) l",
            "Any {A = R} (λ w. Same (record w {a = n}) w) l",
            "AnyFirst l (λ p. On (keep (p i)))",
            "At (λ x. ℕ) {a = 0} k × At (λ x. ℕ) {a = 1} k",
            "at (λ x. ℕ) {a = 0} k ≡ at (λ x. ℕ) {a = 1} k",
            "At (λ x. ℕ) {a = x- } x-",
            "At P {a = 0} x",
            "At' {A = A} {f = f} (glue a i)",
            "at-an-index : Ix aa → Tw\nat-an-index i = elim i [ ",
            "at-an-index",
            "B b",
            "b m",
            "b",
            "b",
            "b",
            "C A B D f g",
            "C A f",
            "C A f",
            "C A",
            "C D A f n",
            "caseless : Wr → Tw\ncaseless w = elim w [ ",
            "caseless",
            "caseless-twice : Pr → Tw\ncaseless-twice p = elim p [ ",
            "caseless-twice",
            "cases : Wr → Tw\ncases w = elim w [ own _ (yea x) ↦ x | pre _ d ↦ aa | free _ d ↦ aa",
            "cases",
            "cov : Wr → Tw\ncov (own _ (yea x)) = x\ncov (pre _ (yea x)) = x\ncov (free _ (yea x)) = x\n",
            "cov",
            "Crossed x y",
            "Dim a b (λ (j : 𝕀). λ p. On (keep (p j)))",
            "Down u",
            "Down {0, κ} {A = ℕ} (record { lower = zero })",
            "Down {0, κ} {A = ℕ} record {lower = 0}",
            "Each {n = 1} x x",
            "elim v as (λ x. Type 0) [ w0 ↦ ℕ | w1 p ↦ Over (keep (p i)) b (λ q. On (keep (q i))) | w2 f u ↦ ℕ ]",
            "f a i",
            "f a i",
            "f a i",
            "f L j",
            "F n A f",
            "Fams a b record {fam = λ p. On (keep (p i))}",
            "Fin (if b then 1 else 0)",
            "Fold (λ y h. Q y × h) S l",
            "Fold {A = ℕ} {B = Type 0 × ℕ} (λ y h. elim y as (λ x. Type 0 × ℕ) [ zero ↦ h | suc k ↦ (h.0, k) ]) S l",
            "from lib.Low use Tw, {leaf}, yea, W, mk, Q\n\nt : (w : W) → {ty}\nt w = {body}\n"
            "goal",
            "Good {1} (λ X. (z : X) → Has z)",
            "Good {1} (λ X. (z : X) → Has z)",
            "H C n f",
            "H C n f",
            "H {A = ℕ} k [] × H {A = ℕ → ℕ} k []",
            "H10 x (λ m. m) y",
            "H12 {a = 0} k tg × H12 {a = 1} k tg",
            "H13 {a = 0} {b = 0} k tg tg × H13 {a = 0} {b = 1} k tg tg",
            "H2 {n = 0} k tg × H2 {n = 1} k tg",
            "H3 {R = record {car = ℕ; pnt = 0}} k tr × H3 {R = record {car = ℕ; pnt = 1}} k tr",
            "H5 {n = 0} v tg × H5 {n = 1} v tg",
            "H7 k (λ n. n) ys",
            "H8 {a = 0} p tg × H8 {a = 1} p tg",
            "Holds (Here (stay (λ (k : 𝕀). f (L k)) j))",
            "Holds (Here (stay (λ (k : 𝕀). p k) j))",
            "Holds (Here (stay (λ (k : 𝕀). x) j))",
            "Holds (Here (stay {A = ℕ} (λ (k : 𝕀). 0) j))",
            "Holds (Here (still a i))",
            "Holds (Here a)",
            "Holds (Ln (λ j. s j j) (still a))",
            "Holds (Over (λ (k : 𝕀). B 0) b)",
            "i",
            "in operator form: {tree}: {printed}"
            "InByCases {ℓ} n x",
            "InDrops {ℓ} x",
            "InJoined {κ, ℓ} x",
            "InKeep {κ, ℓ} x",
            "Is B (vproj i v e)",
            "Is B (vproj i v e)",
            "item {n = 0} k tg × item {n = 1} k tg",
            "j",
            "K A f",
            "K A f",
            "K A f",
            "k ys",
            "k",
            "k",
            "k",
            "k",
            "k",
            "k",
            "k",
            "k",
            "k",
            "K2 xs p",
            "K2 {z = λ n. n} xs pt2",
            "Keeps (λ C X. C.id {X = X})",
            "l i",
            "Later {A = ℕ} 0 (λ C X. C.id {X = X})",
            "leveled {ℓ} : (A : Type ℓ) → Lv → Tw\nleveled A (lv _ (yea x)) = x\n",
            "leveled",
            "leveled-case {ℓ} : (A : Type ℓ) → Lv → Tw\nleveled-case A w = elim w [ lv _ (yea x) ↦ x",
            "leveled-case",
            "m + (n + k) ≈ m",
            "m + suc n ≈ suc (m + n)",
            "m n k",
            "m n",
            "m ≈ m → m ≈ m × m ≈ m",
            "m",
            "n l",
            "n x",
            "nm { -n = 0} tg",
            "np { !n = x! } tg"
            "O H C A f",
            "O H C A f",
            "Of (x, x) t",
            "On (const a i)",
            "On (elim v as (λ n x. ℕ) [ stop ↦ a | step n p u ↦ keep (p i) ])",
            "On (elim v as (λ x. ℕ) [ w0 ↦ a | w1 p ↦ keep (p i) | w2 f (u → h) ↦ keep (f h i) ])",
            "On (p i)",
            "On (s i j)",
            "OnFamily {a = a} (λ i. λ x. a)",
            "OnG {f = f} (gp a i)",
            "OnL {ℓ} {f = f} (lp a i)",
            "OnLine {a = a} {b = a} (λ i. a)",
            "OnLine {a = a} {b = b} (λ i. p i)",
            "OnLines {a = a} (λ x. λ i. a)",
            "OnS {f = f} (S1.sp a i)",
            "OnSquare {a = a} (λ i j. a)",
            "outer : Hp → Tw\nouter h = help h\n  where\n    help : Hp → Tw\n    help (hp _ (yea x)) = x\n",
            "outer",
            "Over a a (elim r as (λ x. Line a a → Type 0) [ pt ↦ λ q. On (keep (q i)) | around j ↦ λ q. On (keep (q i)) ])",
            "Over a b (elim v as (λ x. Line a b → Type 0) [ w0 ↦ λ q. On (keep (q i)) | w1 p ↦ λ q. On (keep (q i)) | w2 f u ↦ λ q. On (keep (q i)) ])",
            "Over a b (λ p. On (keep (p i)))",
            "Over a b (λ p. On (p i))",
            "P (◌≤◌ a)",
            "P (◌≤◌ a)",
            "p j",
            "p j",
            "p x y",
            "P x",
            "p",
            "Pairs a b (λ p. On (keep (p i)), λ q. On (keep (q i)))",
            "pasted",
            "Path ((Line a b → ℕ) × ℕ) (λ p. keep (p i), a) (λ p. keep (p i), a)",
            "Path (Line a b → ℕ) (λ p. keep (p i)) (λ p. keep (p i))",
            "primed : Pr → Tw\nprimed x' = aa\n",
            "primed",
            "pub data Tw : Type 0 where\n  {con} yea : Tw\n\npub data W : Type 0 where\n  mk : ({word} : Tw) → Tw → W\n"
            "pub data Tw : Type 0 where\n  {con} yea : Tw\n\npub data W : Type 0 where\n  mk : ({word} : Tw) → Tw → W\n\n\
            "Q S l",
            "r A",
            "r n",
            "refused",
            "S l",
            "Same ((F.at n).comp {X = A} {Y = A} {Z = A} f f) f",
            "Same ((the-cat 0 C).comp {X = A} {Y = A} {Z = A} f f) f",
            "Same ((tom C).comp {X = A} {Y = A} {Z = A} f f) f",
            "Same (a * a * 𝟙) a",
            "Same (a ∙ a) (a ▹ a)",
            "Same (C.comp {X = A} {Y = A} {Z = A} f f) (D.comp f n)",
            "Same (C.comp {X = A} {Y = B} {Z = D} f g) (C.comp {X = A} {Y = B} {Z = D} f g)",
            "Same (C.id {X = A}) (C.id {X = A})",
            "Same (C.join {X = A} {Y = A} {Z = A} f f) f",
            "Same (C.then {X = A} {Y = A} {Z = A} f (C.unit {X = A})) f",
            "Same (C.then {X = n} {Y = n} {Z = n} f f) f",
            "Same (C.then {X = n} {Y = n} {Z = n} f f) f",
            "Same (cons zero []) []",
            "Same (hcom 0 1 a [ ]) a",
            "Same (K.comp {X = A} {Y = A} {Z = A} f f) f",
            "Same (K.comp {X = A} {Y = A} {Z = A} f f) f",
            "Same (K.comp {X = A} {Y = A} {Z = A} f f) f",
            "Same (none {A = ℕ}) (none {A = ℕ})",
            "Same (none {A = ℕ}) none",
            "Same (p.pick x y) x",
            "Same (r.held n) n",
            "Same (r.val.id {X = A}) (r.val.id {X = A})",
            "Same (T.snd.comp {X = A} {Y = A} {Z = A} f f) f",
            "Same (T.snd.comp {X = A} {Y = A} {Z = A} f f) f",
            "Same (◌*◌ a) (◌*◌ a)",
            "Same (𝓝.mul a a) 𝓝.one",
            "Same (𝓣.right.mul a a) 𝓣.right.one",
            "Same [] (cons 0 (cons x []))",
            "Same {A = Glued ℕ Q} (glued {x = x} p y i) (glued {x = x} p y i)"
            "Same {A = Glued} (glued {x = x} p y i) (glued {x = x} p y i)"
            "Same {A = List ℕ} (cons 0 []) []",
            "Same {A = M → M} (λ x. x * 𝟙) (λ x. x)",
            "Same {A = M → M} (λ x. x * 𝟙) (λ x. x)",
            "Same {A = ℕ → ℕ} (λ n. n) (λ n. n)",
            "Same {A = ℕ → ℕ} (λ n. n) (λ n. n)",
            "Same₁ {A = (C : Cat) → (X : C.Ob) → C.Hom X X} (λ C X. C.id {X = X}) (λ C X. C.id {X = X})",
            "T A f",
            "T A f",
            "t x",
            "Takes (λ C X. C.id {X = X})",
            "Then (λ C X. C.id {X = X}) {A = Tac → ℕ → ℕ} (λ C n. C.comp n n)",
            "through-another",
            "through-the-other",
            "TRm record { -f = x-; g- = x- }",
            "twice : Ww → Tw\ntwice w = elim w [ ww (dd _) ee ↦ aa | ww ee _ ↦ aa",
            "twice",
            "Two a b (λ p q. Same (p i) (q i))",
            "Two {ℓ, κ} A",
            "u : Same {A = ℕ} (idl 0) 0"
            "under-a-dimension",
            "Up { -ℓ} ℕ",
            "Up {ℓ- } ℕ"
            "V i A A (λ a. idf a, c) → ℕ",
            "V i A A (λ a. idf a, c) → ℕ",
            "v",
            "v",
            "w",
            "Wraps (λ C X. C.id {X = X})",
            "Wrap₂ (λ r. r.before.pick m m)",
            "x y",
            "x y",
            "x",
            "x",
            "x",
            "x",
            "x",
            "xs z p",
            "xs",
            "{:?}",
            "{:?}",
            "{A : Type ℓ} (a : A) (i : 𝕀) → Holds (Here (still a i))",
            "{A : Type ℓ} (a : A) (s : Ln (still a) (still a)) → Holds (Ln {A = Ln a a} (λ j. s j j) (still a))",
            "{A : Type ℓ} (a : A) → Holds (Here a)",
            "{A : Type ℓ} {x : A} (p : Ln x x) (j : 𝕀) → Holds (Here (stay (λ k. x) j))",
            "{A : Type ℓ} {x y : A} (p : Ln x y) (j : 𝕀) → Holds (Here (stay (λ k. p k) j))",
            "{A B : Type ℓ} (f : A → B) (L : 𝕀 → A) (j : 𝕀) → Holds (Here (stay (λ k. f (L k)) j))",
            "{a}"
            "{a}: {notes}"
            "{a}: {said}"
            "{context}"
            "{n}"
            "{n}: {said}"
            "{n}: {said}"
            "{PRE}
            "{PRE}
            "{PRE}
            "{PRE}\ndata Tg (n : ℕ) : Type 0 where\n  tg : Tg n\n\nf : {{ {a} : ℕ }} → Tg {a} → ℕ\nf x = {a}\n"
            "{PRE}\ndata Tg (n : ℕ) : Type 0 where\n  tg : Tg n\n\nf : {{ {a} : ℕ }} → Tg {a} → ℕ\nf {group} x = {a}\n"
            "{PRE}\n{app}\nabbrev w : ℕ\nw = app {given} {body} zero\n"
            "{PRE}{decls}\nabbrev l : ℕ\nl = const zero (rfl {given})\n"
            "{PRE}{decls}\nv : Fam\nv = fam {given} (λ x. tg)\n"
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{}",
            "{}",
            "{}",
            "{κ ℓ}",
            "{κ ℓ}",
            "{κ ℓ}",
            "{κ ℓ}",
            "{κ}",
            "{ℓ κ}",
            "{ℓ κ}",
            "{ℓ}",
            "{ℓ}",
            "{ℓ}",
            "{ℓ}",
            "{ℓ}",
            "α a s",
            "◌≈◌ {A = Under k} under under",
            "◌≈◌ {A = ℕ} 1 (if b then 1 else 0)",
            "◌≤◌ a a",
            "◌≤◌ a a",
            "𝓝 a",
            "𝕀 → (i : 𝕀) → ℕ [ i = 0 ↦ a ]",
            && !said.contains("computed as far as they go"),
            && said.contains("`Over a a (λ p. On (keep {A = ℕ} (p i)))`")
            &[
            &["help (hp _ (nay _)) = …"],
            &["ia _ kept"],
            &["leveled A (lv _ (nay _)) = …"],
            &["lv _ (nay _)"],
            &["own _ (nay _)"],
            &["own _ _", "pre _ _", "free kept _"],
            &["primed (two _ _) = …"],
            &["ww (dd _) (dd _)"],
            &["x'", "two _ _"],
            &format!("\n  back{k} : {telescope}{result} → {shown}\n  back{k} {binders} it = it\n");
            &format!("\nback{k} : {telescope} → ({result}) → {shown}\nback{k} {binders} it = it\n");
            &format!("\nback{k} : {telescope} → ({result}) → {shown}\nback{k} {binders} it = it\n");
            &format!("\nback{k} : {telescope} → {result} → {shown}\nback{k} {binders} it = it\n");
            &format!("\nback{k} : {telescope}({result}) → {shown}\nback{k} {binders} it = it\n");
            &format!("\nback{k} : {telescope}({result}) → {shown}\nback{k} {binders} it = it\n");
            &format!("{PRE}\n{app}\nabbrev w : ℕ\nw = app {body} _\n"),
            &format!("{PRE}{decls}\nabbrev l : ℕ\nl = const zero rfl\n"),
            &format!("{PRE}{decls}\nv : Fam\nv = fam (λ x. each x)\n"),
            &text(&format!("{{! let hh : {print} = ?q in hh !}}")),
            (
            (
            (
            (
            (
            (
            ("a-face", LITERAL.to_string()),
            ("a-function-by-a-name", SHOWN),
            ("a-functions-result", "P (k ((g n).id {X = x}))"),
            ("a-path", "P (k ((p i).id {X = x}))"),
            ("a-path-by-a-name", "P (k ((p i).id {X = x}))"),
            ("a-subtype", ".id {X = x}))"),
            ("a-tuple", ".id {X = x}))"),
            ("at-parameters", "P (h (λ o. o.unit {X = 0}))"),
            ("both", "{A : Type ℓ} → A → {m : ℕ} → P m → A"),
            ("dash", "ℕ → { -m : ℕ} → P -m → ℕ"),
            ("f (mk _ yea) = yea\n".to_string(), word.to_string()),
            ("inblock", "{X : Type 0} → X → X → {m : ℕ} → P m → X"),
            ("inside", "((a : ℕ) → P a) → {m : ℕ} → P m → (b : ℕ) → P b"),
            ("k", "ℕ → {m : ℕ} → P m → ℕ"),
            ("kept", format!("z ≔ {LITERAL} : Rc")),
            ("lead", "{m : ℕ} → (n : ℕ) → P m → P n → ℕ"),
            ("none", "(n : ℕ) → P n → ℕ"),
            ("pasted", format!("z ≔ {LITERAL} : Rc")),
            ("R.op", "(r : R) → r.Ob → {m : ℕ} → P m → r.Ob"),
            ("shown-by-a-lets-name", "P (k (c.id {X = x}))"),
            ("spelled", "(n' : ℕ) → P n' → {n : ℕ} → P n → ℕ"),
            ("the-faces-of-a-case", LITERAL.to_string()),
            ("twice", "{n : ℕ} → P n → {n : ℕ} → P n → ℕ"),
            (c.type_of("matched", antt_terms::StackBudget::UNLIMITED)).expect("admitted"),
            (d.errors.iter().find(|e| e.kind == EK::RewriteNoOccurrence)).expect("no occurrence");
            (e.expected().as_deref(), e.actual().as_deref()),
            (Some(one), Some(zero))
            )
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
            .chain(
            .collect();
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<String>>()
            .collect::<Vec<String>>()
            .collect::<Vec<String>>()
            .collect::<Vec<String>>()
            .collect::<Vec<String>>()
            .collect::<Vec<String>>()
            .collect::<Vec<String>>()
            .collect::<Vec<String>>()
            .collect::<Vec<String>>()
            .decls
            .expect("refused");
            .filter(|d| d.status != Status::Admitted)
            .filter(|d| d.status != Status::Admitted)
            .filter(|d| d.status != Status::Admitted)
            .filter(|d| d.status != Status::Admitted)
            .filter(|d| d.status != Status::Admitted)
            .filter(|l| l.len() < 200)
            .filter(|l| l.len() < 200)
            .find(|d| d.name == "refused")
            .iter()
            .join("\n")
            .join("\n")
            .lines()
            .lines()
            .map(|d| format!("{}: {:?}", d.name, d.errors))
            .map(|d| format!("{}: {:?}", d.name, d.errors))
            .map(|d| format!("{}: {:?}", d.name, d.errors))
            .map(|d| format!("{}: {:?}", d.name, d.errors))
            .map(|d| format!("{}: {:?}", d.name, d.errors))
            .map(|d| format!("{}: {:?}", d.name, d.errors))
            .map(|k| format!("g{k}"))
            .map(|k| goal(c, &format!("g{k}")).1)
            .map(|k| goal(c, &format!("g{k}")).1)
            .map(|k| goal(c, &format!("g{k}")).1)
            .map(|k| goal(c, &format!("g{k}")).1)
            .map(|k| goal(c, &format!("g{k}")).1)
            .map(|k| goal(c, &format!("g{k}")).1)
            .map(|k| goal(c, &format!("g{k}")).1)
            .map(|k| goal(c, &format!("g{k}")).1)
            .map(|k| goal(c, &format!("g{k}")).1)
            .map(|k| goal(c, &format!("g{k}")).1)
            .map(|k| goal(c, &format!("g{k}")).1)
            .map(|k| goal(c, &format!("g{k}")).1)
            .map(|k| goal(c, &format!("g{k}")).1)
            .map(|k| goal(c, &format!("g{k}")).1)
            .map(|k| goal(c, &format!("g{k}")).1)
            .map(|k| goal(c, &format!("g{k}")).1)
            .map(|k| goal(c, &format!("g{k}")).1)
            .map(|k| goal(c, &format!("g{k}")).1)
            .map(|k| goal(c, &format!("g{k}")).1)
            .map(|k| of(&format!("g{k}")))
            .map(|k| {
            .map(|k| {
            .map(|name| {
            .map(|shown| {
            // (`idl 0` has its type from its place, which `Same`'s `A` fixes)
            // (a name that nothing uses is not printed: so one that is used)
            // (a type that was written by the name of a `let`)
            // (an error by its words: a term among a message's parts is debug-printed in the core syntax)
            // (nor in a form that is printed later by the record's names: the computed form reads as the goal does, and is not shown)
            // (the control: nothing in the declaration binds the spelling)
            // (the first arrow ends the telescope that the clause binds)
            // (where the constructor comes in under an `as` name, its print is not checked here: pasting it back is)
            // (without what the goal computes to)
            0 | 1 => format!("({} {a} {b})", two[k % two.len()]),
            [
            ["k", "h"].map(|name| {
            ["u", "b"].map(|name| {
            [format!("len {group}"), format!("box {group}")],
            ]);
            ],
            ],
            _ => (String::new(), *ty),
            _ => format!("({} {a})", one[k % one.len()]),
            again += &format!(
            antt_terms::with_large_stack(move |stack| {
            assert!(
            assert!(
            assert!(
            assert!(!all.contains("C.comp A A A"), "{name}: {all}");
            assert!(!all.contains("C.comp A A A"), "{name}: {all}");
            assert!(!all.contains("C.id X"), "{name}: {all}");
            assert!(!boundary.contains("λ A a. a"), "{name}: {boundary}");
            assert!(all.contains(SHOWN), "{name}: {all}");
            assert!(all.contains(SHOWN), "{name}: {all}");
            assert!(all.contains(shown), "{name}: {all}");
            assert!(boundary.contains(&shown), "{name}: {boundary}");
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            assert!(said(name).contains(".id {X = x})"), "{}", said(name));
            assert!(said.contains(p), "{name}: {p}: {said}");
            assert_eq!(c.ty(name).as_deref(), Some(signature), "{name}");
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::HasHoles, "{name}: {said:?}");
            assert_eq!(goal(c, name).1, shown, "{name}");
            assert_eq!(goal(c, name).1, shown, "{name}");
            assert_eq!(goal(row, &primed, body), primed, "{}: {body}", row.2);
            assert_eq!(goal(row, written, body), primed, "{}: {body}", row.2);
            assert_eq!(refused, name == "refused", "{name}: {said:?}");
            assert_eq!(run(&format!("{written}{filled}\n")), None, "{filled}");
            assert_eq!(stated, *ty);
            assert_eq!(t.errors.len(), 0, "{text}: {:?}", t.errors);
            c.normal_form("hidden").expect("a normal form"),
            c.type_of("t", stack).expect("admitted"),
            context.contains("s : Same k k") && context.contains(&format!("u : {zero}")),
            continue;
            d.errors
            d.errors.first().expect("an error").message.finding()
            d.errors[0].kind,
            d.errors[0].message.finding()
            d.errors[0].message.finding()
            d.errors[0].words()
            d.errors[0].words().into_owned()
            d.errors[0].words().into_owned()
            d.goals[0].goal_text()
            e.message.finding()
            edits,
            EK::RewriteMotiveIllTyped,
            false => {
            false => {
            for a in below {
            for a in below {
            for a in below {
            for d in &c.decls {
            for d in &c.decls {
            for d in &c.decls {
            for d in &c.decls {
            for d in &c.decls {
            format!("((x : X) × R x × {d})"),
            format!("((x : X) × {d} × R x)"),
            format!("((y : X) × R y × {product})"),
            format!("(({d} → X) → {e})"),
            format!("(c : D{DEEP}) (x y : ℕ) → Same (({plain}).pick x y) x"),
            format!("(c : E{DEEP}) (x y : ℕ) → Same ({applied}.pick x y) x"),
            format!("(X × X × {d})"),
            format!("(X × {d} × X)"),
            format!("(X × {d})"),
            format!("(X × {product} × X)"),
            format!("(X × {product})"),
            format!("(X → {d})"),
            format!("(X → {product})"),
            format!("({d} × X × X)"),
            format!("({d} × X)"),
            format!("({d} × {d})"),
            format!("({d} → X)"),
            format!("({d} → {e} → {d})"),
            format!("({product} × X)"),
            format!("({product} → X)"),
            format!("({product} → {product})"),
            format!("(¬◌ ({d} → {e}))"),
            format!("(◌⊞◌ ({d} → X) {e})"),
            format!("abbrev app : {{ {a} B : Type 0 }} → ({a} → B) → {a} → B\napp f x = f x\n");
            format!("Same ({applied}.pick x y) x"),
            format!("Same ({shown}.pick x y) x"),
            format!("{before}{more}{after}\n")
            format!("{TWO}{data}t : (e : Id (Box ff) (box tt) (box tt)) → {ty} → Two\nt e x = ?\n")
            goal(c, "g0").1,
            goal(c, "inside").1,
            goal(c, "outside").1,
            let (context, _) = goal(c, name);
            let (context, _) = goal(c, name);
            let (context, _) = goal(c, name);
            let (low, dir) = (low.clone(), dir.clone());
            let (telescope, result) = ty.split_once(" → ").expect("a telescope");
            let all = format!("{:?} {:?} {said:?}", d.goals, d.obligations);
            let all = format!("{:?} {said:?}", d.goals);
            let all = format!("{:?}", d.goals);
            let all = format!("{:?}", d.goals);
            let boundary = format!("{:?}", d.goals[0].boundary);
            let c = check_with(&text, "lib.App", &mut files, CheckOptions::on(stack));
            let d = c.decls.iter().find(|d| d.name == "f").expect("f");
            let d = c.decls.iter().find(|d| d.name == "g").expect("g");
            let d = c.decls.iter().find(|d| d.name == "same").expect("same");
            let d = c.decls.iter().find(|d| d.name == name).expect("reported");
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let e = (d.errors.iter().find(|e| e.kind == EK::RewriteNoOccurrence))
            let filled = proposed.replace('…', "yea");
            let goal = goal(c, &format!("g{k}")).1;
            let is_elim = before.contains("elim");
            let line = context.lines().find(|l| l.trim().starts_with(of));
            let line = lines.find_map(|line| line.strip_prefix("u : "));
            let line = lines.find_map(|line| line.strip_prefix("u : "));
            let more: String = match (filled, is_elim) {
            let mut files = MemoryModules([("lib.Low".to_string(), low)].into_iter().collect());
            let mut lines = context.lines().map(str::trim);
            let mut lines = context.lines().map(str::trim);
            let proposed = (super::told_to_write_whole(&said).into_iter())
            let refused = d.status == Status::Rejected;
            let said = run(&written).expect("a clause is missing");
            let said: Vec<String> = d.errors.iter().map(|e| e.message.to_string()).collect();
            let said: Vec<String> = d.errors.iter().map(|e| e.message.to_string()).collect();
            let said: Vec<String> = d.errors.iter().map(|e| e.message.to_string()).collect();
            let stated = goal.split("  (computed").next().expect("a first part");
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            let text = format!("from lib.Low use Tw, {leaf}, yea, W, mk\n\nf : W → Tw\n{clauses}");
            let x = d.goals[0].context.last().expect("x");
            line("levels", "u :"),
            line.expect("u's line").to_string()
            line.expect("u's line").to_string()
            line.unwrap_or_else(|| panic!("{name}: {context}"))
            matches!(row.kernel, crate::elab::KernelRef::Sealed(_)),
            missing,
            None => (String::new(), *ty),
            notes.contains(&format!("give it as `{group}`")),
            plain,
            row.kernel
            said("absent")
            said("absent").starts_with("`{ -B = …}`: no implicit argument `-B` is expected here"),
            said("by-clauses")
            said("by-clauses")
            said("no-update")
            said.contains("`g1 {n = m} hl`")
            said.contains("expected type `G1 {n = 1} x'`, but this has type `G1 {n = 0} x`"),
            said.contains("expected type `◌≡◌ {A = A} y x`, but this has type `◌≡◌ {A = A} x y`"),
            said.contains(&format!("; give it as `app {group}`")),
            said.contains(&format!("`{zero}`")) && said.contains(&format!("`{one}`")),
            said.contains(&format!("write `{group}` at that `fam`")),
            said.contains(&format!("write `{group}` at that `k`")),
            Some((telescope, result)) => (format!("{telescope} → "), result),
            Some((telescope, result)) if telescope.starts_with('(') => {
            t.goals[0].goal_text()
            trees.extend([
            trees.extend([format!("({op} {a} X)"), format!("({op} X {a})")]);
            trees.extend(below.iter().map(|a| format!("({op} {a})")));
            trees.extend(below.iter().map(|a| format!("({op} {a})")));
            trees.push(format!("(if◌then◌else◌ x x {a})"));
            trees.push(format!("(if◌then◌else◌ x {a} x)"));
            trees.push(format!("(if◌then◌else◌ {a} x x)"));
            trees.push(format!("({op} {a})"));
            trees.push(format!("(◌⟨◌⟩◌ x x {a})"));
            trees.push(format!("(◌⟨◌⟩◌ x {a} x)"));
            trees.push(format!("(◌⟨◌⟩◌ {a} x x)"));
            true => (String::new(), *ty),
            true => (String::new(), *ty),
            true,
            true,
            true,
            true,
            true,
            x.ty.as_ref().expect("a variable has a type").glued.clone()
            |c| {
            |c| {
            }
            }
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
            })
            })
            })
            })
            },
            },
            };
         apd : {{A : Type 0}} {{B : A → Type 0}} → ((a : A) → B a) → (a : A) → B a\napd f a = f a\n\n\
         bigv : (n : ℕ) → Box ({big}) n\nbigv n = box\n\nt2 : (n : ℕ) → G (bigv n)\nt2 n = apd {{B = λ w. G w}} (λ _. ?) (bigv n)\n"
         t : {{n m : ℕ}} (x : Vc ({big}) n) (y : Vc ({big}) m) → Foo x → Foo y → ℕ\nt _ _ a b = ?\n"
        "((x : X) × R x)",
        "(C : Cat) (p : Path Cat C C) (i : 𝕀) (A : (p i).Ob) → Same ((p i).id {X = A}) (p i).id";
        "(C : Cat) → (p : Path Cat C C) → (i : 𝕀) → (A : (p i).Ob) → Same ((p i).id {X = A}) ((p i).id {X = A})"
        "(X × (x : X) × R x)",
        "(X × X × X)",
        "(X × X)",
        "\nabbrev back-bound : Type 1\nback-bound = {}\n\nabbrev back-bound-short : Type 1\nback-bound-short = {}\n",
        "\nabbrev back-siblings : Type 1\nback-siblings = {}\n",
        "\nbound : ((C : Cat) (A : C.Ob) (f : C.Hom A A) → Same (C.comp f f) f) → ℕ\nbound u = ?\n",
        "\ndata Wraps : ((C : Cat) (X : C.Ob) → C.Hom X X) → Type 1 where\n  wraps : (f : (C : Cat) (X : C.Ob) → C.Hom X X) → Wraps f\n\nabbrev back-an-index : Type 1\nback-an-index = {}\n",
        "\nLater : {{A : Type 0}} → A → ((C : Cat) (X : C.Ob) → C.Hom X X) → Type 0\nLater a f = ℕ\n\nabbrev back-later : Type 0\nback-later = {}\n",
        "\nrecord Asks : Type 1 where\n  asks : ((C : Cat) (X : C.Ob) → C.Hom X X) → Type 0\n\nabbrev back-a-fields-argument : Asks → Type 0\nback-a-fields-argument a = {}\n",
        "\nrecord Deep : Type 1 where\n  before : Picks\n\ndata Wrap₂ : (Deep → ℕ) → Type 1 where\n  wrap₂ : (f : Deep → ℕ) → Wrap₂ f\n\nabbrev back-a-chain : ℕ → Type 1\nback-a-chain m = {}\n",
        "\nrecord Keeps (f : (C : Cat) (X : C.Ob) → C.Hom X X) : Type 0 where\n  kept : ℕ\n\nabbrev back-a-parameter : Type 0\nback-a-parameter = {}\n",
        "\nTakes : ((C : Cat) (X : C.Ob) → C.Hom X X) → Type 0\nTakes f = ℕ\n\nabbrev back-an-argument : Type 0\nback-an-argument = {}\n",
        "\nThen : ((C : Cat) (X : C.Ob) → C.Hom X X) → {{A : Type 1}} → A → Type 0\nThen f a = ℕ\n\nabbrev back-then-none : Type 0\nback-then-none = {}\n\nabbrev back-under-a-λ : Type 0\nback-under-a-λ = {}\n",
        "Beside ((p : D0) → Same (p.pick {A = ℕ} 0 0) 0) ((p : Tac) → Same (p.comp {P = ℕ} 0 0) 0)"
        "from lib.Low use ℕ, zero, Tg, pd, Big2
        "Hb (bx (λ x. Foo x))  (unfolded: Hb (bx (λ x. ℕ)))"
        "Held a b (hold (λ v. elim v as (λ x. ℕ) [ w0 ↦ a | w1 p ↦ keep {A = ℕ} (p i) ]))"
        "Held a b (hold (λ z. elim v as (λ x. Pick a b z) [ w0 ↦ a | w1 p ↦ keep {A = ℕ} (p i) ]))"
        "let b : ℕ → ℕ = ?1 a i in Pk (keep {A = ℕ} {f = b} (glue a i))"
        "mod _ {A : Type 0} (a : A) where\n  data Box : Type 0 where\n    box : A → Box\n\n";
        "Q ((x : X) × R x × X ≈ X)"
        "Q (elim w as (λ x. Tw) [ mk Prim b ↦ b ])",
        "Q (X ≈ X × (x : X) × R x)"
        "Same (C.comp {X = A} {Y = A} {Z = A} f f) (C.comp {X = A} {Y = A} {Z = A} f f)";
        "Same {A = Vq ℕ (suc (suc n))} (vswap a b v i) (vswap a b v i)"
        "t : Q (λ u. k {u = u}) → ℕ\nt y = let z : Unit {0} → Type 0 = _ in let w : Q z = y in ?\n";
        "{bare} of {count} lose a pair of parentheses"
        "{head}"
        "{head}"
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{pre}
        "{PRE}\ndata Box (A : Type 0) (n : ℕ) : Type 0 where\n  box : Box A n\n\nG : {{n : ℕ}} {{A : Type 0}} → Box A n → Type 0\nG b = ℕ\n\n\
        "{PRE}\ndata Vc (A : Type 0) (n : ℕ) : Type 0 where\n  vc : Vc A n\n\nFoo : {{n : ℕ}} → Vc ({big}) n → Type 0\nFoo v = ℕ\n\n\
        "{PRE}\nk : (a : ℕ) (i : 𝕀) → ((ℕ [ i = 0 ↦ a | i = 1 ↦ a ]) → ℕ) → ℕ\nk a i f = a\n"
        "{PRE}{block}\n  g : (gp : ℕ) (f : A → A) (a : A) (i : 𝕀) → OnG {{f = f}} (G.gp a i)\n  g = λ gp f a i. ?\n"
        "{PRE}{block}\n  g : (S1 : ℕ) (f : A → A) (a : A) (i : 𝕀) → OnS {{f = f}} (sp a i)\n  g S1 f a i = ?\n"
        "{PRE}{decls}
        "{PRE}{decls}
        "{PRE}{decls}
        "{PRE}{decls}
        "{PRE}{decls}
        "{PRE}{decls}\nback : Q₁ low → {shown}\nback it = it\n\nback' : {matched}\nback' = q₁\n"
        "{PRE}{decls}\nbad : (a : ℕ) (i : 𝕀) → Over a a (λ p. On (keep (p i))) → Over a a (λ p. On (suc (keep (p i))))\nbad a i x = x\n"
        "{PRE}{decls}\n{sym}\nsym {{A = A}} {{x = x}} {{y = y}} p = ?\n\n{at}\nat {{A = A}} {{x = x}} {{y = y}} q i = ?\n"
        "{said}"
        "{shown}"
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        &format!("{pre}\ng : ℕ → ℕ\ng a = k a 0 (λ x. ?)\n"),
        &shown[..shown.len().min(80)]
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("!A", "{ !A = ▢}"),
        ("!n!", "{ !n! = !n! }"),
        ("!n", "{ !n = zero }", "{ !n = suc _}"),
        ("", "(i : 𝕀) → Around (round i)", "i", "Around (round i)"),
        ("", "Eq {A = ℕ} zero zero", "", "Eq {A = ℕ} 0 0"),
        ("", "Fam ℕ (λ n. List ℕ)", "", "Fam ℕ (λ n. List ℕ)"),
        ("", "Good {1} (λ X. Boxed X)", "", "Good {1} (λ X. Boxed X)"),
        ("", "Good {1} (λ X. X)", "", "Good {1} (λ X. X)"),
        ("", "Takes (Boxed {0})", "", "Takes (Boxed {0})"),
        ("(a : A)", "a ≤' a", "a", "a ≤' a"),
        ("(a : A)", "⌊ a ⊔ a ⌋ ≤ a", "a", "⌊ a ⊔ a ⌋ ≤ a"),
        ("(a : A)", "◌≤''◌ a a", "a", "◌≤''◌ a a"),
        ("(a : A)", "◌⊗◌ a a ≤ a", "a", "◌⊗◌ a a ≤ a"),
        ("(a : A)", "◌⊩◌ a a", "a", "◌⊩◌ a a"),
        ("(a : M) → Same (a * 𝟙) a", "a", "Same (a * 𝟙) a"),
        ("(a : M) → Same (a * 𝟙) a", "𝓜", "Same (𝓜 * 𝟙) 𝓜"),
        ("(a : M) → Same (a * 𝟙) a", "𝟙", "Same (𝟙 * 𝓜.one) 𝟙"),
        ("(a : M) → Same (◌⋆◌ a one) a", "a", "Same (◌⋆◌ a one) a"),
        ("(a : ℕ) (f : ℕ → ℕ) → Both a f", "a f", "Both a f"),
        ("(a : ℕ) → (i : 𝕀) → Takes i a", "(i : 𝕀) → Takes i a"),
        ("(a : ℕ) → (i : 𝕀) → ℕ [ ]", "(i : 𝕀) → ℕ [ ]"),
        ("(a : ℕ) → Both a (λ n. n)", "a", "Both {B = ℕ} a (λ n. n)"),
        ("(a : ℕ) → OnFun (λ i. a)", "a", "OnFun (λ (i : 𝕀). a)"),
        ("(a : ℕ) → Same {A = ℕ} (◌▸◌ 0) a", "Same (◌▸◌ 0) a"),
        ("(a : ℕ) → Same {A = ℕ} (◌◂◌ a) a", "Same (◌◂◌ a) a"),
        ("(a b : A)", "(a ⊔ b) ⊢ a", "a b", "a ⊔ b ⊢ a"),
        ("(a b : A)", "a ≤ b → b ≤ a", "a b", "a ≤ b → b ≤ a"),
        ("(a b : A)", "a ≤ b", "a b", "a ≤ b"),
        ("(f : Fn) (m : ℕ) → (f ∘ f) m ≈ m", "f m", "◌∘◌ f f m ≈ m"),
        ("(f : ℕ → ℕ) → Same (f zero) zero", "f", "Same (f 0) 0"),
        ("(f : ℕ → ℕ) → Same f (λ n. n)", "f", "Same f (λ n. n)"),
        ("(k : ℕ) (ys : List ℕ) → H k ys", "k ys", "H k ys"),
        ("(l : Late) → Fin l.told.0", "l", "Fin l.told.0"),
        ("(m : ℕ) (v : Vec) → (m ∷ v) ≈ v", "m v", "m ∷ v ≈ v"),
        ("(m : ℕ) → (m ≈ m) → m ≈ m", "m", "m ≈ m → m ≈ m"),
        ("(m : ℕ) → Fin (either 0 [] m)", "m", "Fin (either 0 [] m)"),
        ("(m : ℕ) → m ≈ suc m", "m", "m ≈ suc m"),
        ("(m : ℕ) → pos m ≈ neg m", "m", "pos m ≈ neg m"),
        ("(m : ℕ) → Same (suc m) m", "m", "Same (suc m) m"),
        ("(m : ℕ) → suc (suc m) ≈ m", "m", "suc (suc m) ≈ m"),
        ("(m : ℕ) → zero ≈ m", "m", "0 ≈ m"),
        ("(m : ℕ) → ¬ (m ≈ m)", "m", "¬ (m ≈ m)"),
        ("(m : ℕ) → ¬ ⟦ m + m ⟧", "m", "¬ ⟦ m + m ⟧"),
        ("(m : ℕ) → ◌+◌ m ≈ ◌+◌ m", "m", "◌+◌ m ≈ ◌+◌ m"),
        ("(m : ℕ) → ◌⊕◌ m m ≈ m", "m", "◌⊕◌ m m ≈ m"),
        ("(m n : ℕ) → suc m ≈ suc n", "m n", "suc m ≈ suc n"),
        ("(m n k : ℕ) → (m + n + k) ≈ m", "m n k", "m + n + k ≈ m"),
        ("(n : ℕ) → fz n ≈ fz n", "n", "fz n ≈ fz n"),
        ("(x : ℕ → [ 0 = 1 ] → [ ])", "x", "f {0} (0 = 1) x"),
        ("(x : ℕ → [ 0 = 1 ] → [ ])", "x", "f {1} (0 = 1) x"),
        ("(x y : ℕ) → Same x y", "x y", "Same x y"),
        ("(φ : 𝔽) (x : ℕ → [ φ ] → Type 0)", "φ x", "f {0} φ x"),
        ("-A", "{ -A = ▢}"),
        ("-n", "{ -n = -n}"),
        ("-n", "{ -n = zero }", "{ -n = suc _}"),
        ("[] ≈ cons zero []", "", "◌≈◌ {A = List ℕ} [] (cons 0 [])"),
        ("A", "{A = ▢}"),
        ("A-", "{A- = ▢}"),
        ("ff ≈ ff", "", "ff ≈ ff"),
        ("n", "{n = n}"),
        ("n", "{n = zero}", "{n = suc _}"),
        ("n-", "{n- = n- }"),
        ("nay", "Prim", "nay"),
        ("Same zero zero", "", "Same {A = ℕ} 0 0"),
        ("Same 𝟘 𝟘", "", "Same 𝟘 𝟘"),
        ("suc zero ≈ suc zero", "", "◌≈◌ {A = ℕ} 1 1"),
        ("Two.tt ≈ Two.tt", "", "◌≈◌ {A = Two} tt tt"),
        ("Wide {A = Lift {0}} lift", "", "Wide {A = Lift {0}} lift"),
        ("zero ≈ zero", "", "◌≈◌ {A = ℕ} 0 0"),
        ("{A : Type ℓ} (a : A) → Holds A", "a", "Holds A"),
        ("{κ ℓ}", "(α : Type κ) → Set {κ, ℓ} α", "α", "Set {κ, ℓ} α"),
        ("{κ}", "(x : Keep {κ, κ}) → InOne {κ} x", "x", "InOne x"),
        ("{κ}", "ULift {0, κ} ℕ", "", "ULift {0, κ} ℕ"),
        ("{ℓ}", "(A : Type ℓ) (b : Boxed A) → Of b", "A b", "Of b"),
        ("{ℓ}", "(A : Type ℓ) (x : A) → Eq x x", "A x", "Eq x x"),
        ("{ℓ}", "(A : Type ℓ) → Boxed A", "A", "Boxed A"),
        ("{ℓ}", "(F : Type ℓ → Type ℓ) → Good F", "F", "Good F"),
        ("{ℓ}", "(x : Shut {ℓ}) → InShut {ℓ} x", "x", "InShut {ℓ} x"),
        (0..cases.len())
        (0..cases.len())
        (0..cases.len())
        (0..cases.len())
        (0..cases.len())
        (0..cases.len())
        (0..cases.len())
        (0..cases.len())
        (0..cases.len())
        (0..cases.len())
        (0..cases.len())
        (0..cases.len())
        (0..cases.len())
        (0..cases.len())
        (0..cases.len())
        (0..cases.len())
        (0..cases.len())
        (0..cases.len())
        (0..count)
        (0..count)
        (0..count)
        (0..n)
        (0..n)
        (block.to_string(), "(λ u. w {u = u})"),
        (c.decls.iter())
        (c.decls.iter())
        (c.decls.iter())
        (c.decls.iter())
        (c.decls.iter())
        (stated.split("  (").next().expect("a first part")).to_string()
        (stated.split("  (").next().expect("a first part")).to_string()
        (top("P (suc n)"), "(λ u. P n {u = u})"),
        (top("Q (λ u. D {u = u})"), "(λ u. D {u = u})"),
        (top("Q (λ u. k {u = u})"), "(λ u. k {u = u})"),
        (top("Q (λ u. r.f {u = u})"), "(λ u. r.f {u = u})"),
        )
        )
        )
        )
        ));
        ));
        ));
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
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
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
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        .chain([
        .collect();
        .map(str::to_string),
        // (`A` is left out: the record lists the variable with its type, though the reader cannot write it)
        // (a constructor of a type with parameters tells nothing of them, so `At'`'s implicit arguments are written: they give `glue` its
        // (a field that is called like a level parameter of the function)
        // (a field whose type is a parameter of its record)
        // (a level, no parameter: `Along {ℓ}` is written, as a constructor tells no level, and gives `ring` its level)
        // (a line that is not in question is printed by the rule all the same)
        // (a λ shows no type, so `{a = a} {b = a}` stay; `OnLine`'s type makes it a λ over a dimension)
        // (and where `z` is left out too, so is `A`)
        // (and with a variable there, which tells it)
        // (at an index that is no variable, the cases are those that the index equations leave possible)
        // (behind a dozen shorthands)
        // (fixities decide the parentheses, as for any operator)
        // (it waits for a later argument of its type, and so does a call that only its place can type)
        // (left out where an argument tells it)
        // (not a λ's binder: a dimension that an extension type binds shows its type, so it may stand in the text of a path that is applied)
        // (of a pattern on the left of a clause)
        // (one place at a time)
        // (one place at a time)
        // (one whose body takes the argument that is left over; and a field of such a variable's field)
        // (or before an arrow, which binds looser than every operator)
        // (pasted, it is read, and as the same type)
        // (pasted, it is the same type)
        // (the argument's own pair apart)
        // (the first arrow ends the telescope that the clause binds)
        // (the one element of a record type with no field is put in by antt)
        // (the position that determines `A` is the first, which holds `m`)
        // (the same of a constructor's implicit field)
        // (the two records have other parameters)
        // (two fields of one name: in a case, and in the cases of an `elim` that has none)
        // (what the clause binds is the telescope in front, if there is one)
        // (where the clause names a variable otherwise than the signature does, the text is none for a signature)
        // `Holds {ℓ} (Here (stay {ℓ} {A = A} (λ (k : 𝕀). x) @ j ⟨x, x⟩))`)
        // `out_s` and `in_s` are not written: antt puts them in
        // `xs` determines `A`; `z`, which a constructor does not tell, is written, and waits
        // `y` determines `n`, and what comes before it waits
        // a `mod _` block's parameter
        // a base type that mentions the dimension: each end is checked against it at that end
        // a body that antt only checks tells nothing: `A` is written
        // a body that uses the dimension
        // a closed number is a numeral, which is read at the type that is expected
        // a closed one needs no fixity
        // a component of a tuple in such a place
        // a constructor; three parts; a prefix operator; a closed one, which needs no fixity
        // a definition of the block for which the block has a fixity line; prefix: one for which it has none
        // a definition of the block, and a term, which antt admits under a name that no text can write
        // a definition's call, by its declared type; and one whose declared type is a shorthand for the record
        // a dimension that a λ binds, in the head of a second application
        // a family whose text fixes its type
        // a field of a value of which the text tells
        // a field that is applied before the next is projected
        // a function by cases, stuck at the declaration
        // a function of `𝕀` into the extension type is not the extension type of two dimensions
        // a function of `𝕀` shows its binder's type
        // a function type in it, and it in a function type
        // a head that is applied to nothing
        // a head's level: `Here {A = A} a` tells it
        // a later argument tells too, if what comes before it can wait
        // a line of types tells its level
        // a link of the chain at which the level does not stand bare
        // a name that two data types share is written bare, and the type that is expected chooses
        // a parameter, an index, a level parameter, a block's parameter
        // a partial element applied: its proof is not written
        // a partial element is written as its body
        // a path between paths, applied twice
        // a path constructor's case; an indexed family, whose field's type mentions an earlier field
        // a path of functions, and a function into paths
        // a path type over a line of types is an extension type like any other
        // a path's application: `still {A = A} a`. (It tells `Here`'s `A` in its turn.)
        // a path's end under a function by cases
        // a projection
        // a record value has its type from where it stands: it is of `ULift {0, κ} ℕ` for every `κ`
        // a record with an implicit parameter
        // a record with parameters, and one that was declared in a block
        // a type by cases that computes at the use
        // a value with a projection; an operator with no fixity is prefix
        // a variable of the context
        // a variable of the context whose type is a shorthand for the record, a shorthand for that, and one that takes an argument
        // a variable of the context, a binder that the text shows with its type, a definition applied
        // a variable of the name's spelling hides it; the other name is still written
        // a variable that hides the opened VALUE's name hides no opened name. (That value's head is then a variable that the reader
        // a λ's binder has its type from where the λ stands: `λ X. X` is of `Type ℓ → Type ℓ` for every `ℓ`
        // a λ's variable
        // above the line, and below the block, the names are not in force
        // also in a case that binds nothing; a λ deeper in a case
        // an `open` line of the top level
        // an alias that drops its argument; the position that determines `A` holds a constructor
        // an application of a variable tells too, whatever stands beside it
        // an end of a type of paths whose base type the text fixes; a component of a tuple there
        // an explicit argument of a head whose text fixes its type; two binders
        // an implicit position after an explicit one; `P a` determines `a` for the check, but not exactly: a `P` can forget it
        // an operand that is in operator form stands bare where it is read back as that operand: between two parts of the name; and
        // an operator one of whose places takes a proof has fewer written arguments than places, and stays prefix
        // an operator with a fixity, and a plain name
        // another parameter with a fixity line of its own
        // another value's fields
        // as an operator of level 2
        // at either end if it binds tighter, or as tightly on the side to which both associate
        // cannot write. The goal's record lists it, so what is projected from it tells `A` all the same.)
        // each position for itself: `a` tells `A`, and the λ does not tell `B`
        // neither level stands bare
        // no face
        // nor is a function of `𝕀` into a subtype the extension type
        // numbers, λs, tuples and a constructor whose fields leave a parameter open are checked against a type, and tell none
        // of two levels the shorthand keeps the first: that one is told, and the group stays for the other's sake
        // of two that could wait for each other one is written
        // one whose head the clause does not name does, in a goal's record, which lists it (it was
        // only the result names `κ`
        // parameters)
        // prefix: a nearer binder takes the spelling, and has no fixity
        // prefix: no fixity is in scope; an implicit argument is written; too few arguments, or too many
        // prefix: the block has no fixity line for it; too few arguments; another with no fixity line
        // so can a λ, unless it holds an `elim` or an update, and a tuple whose type has to compute first
        // so does a binder of the text
        // so the λ tells `Good` no level. With that level written the text fixes the binder's type, and the binder tells in its turn
        // the argument is a type, or a family of types, and a type is at one level
        // the body is a path applied to the dimension: it tells `A`, and so the level; the whole is then `p i` too
        // the body is an application of a variable
        // the cap first and no type
        // the implicit argument that types the binder is told by an argument before the λ, or is written
        // the level stands in the type of an argument whose text fixes its type
        // the shorthand itself: only its result names `ℓ`
        // the true cofibration and the false one, which the kernel makes of these
        // the two halves of ONE goal
        // the whole stands in parentheses, except where it is all that stands between two delimiters, or beside a `×`, which is read
        // three faces
        // too few arguments
        // two positions, each of which tells one of the two
        // two records that share a label, with other implicit arguments
        // two variables: their types tell `A`
        // under a constant λ
        // under a dimension's λ in such a place; a field of a record value in such a place
        // what a case of an `elim` binds, where the text fixes the types of the scrutinee and the motive; the λs with which a case's body begins,
        // what stands under a form that is not written keeps the parentheses that it needs as an operand
        // what the result type alone determines is always written; and such a call tells the `A` of the call around it
        // what the result type alone determines is written
        // where the variable is written, it tells: in a goal's record its line shows its type
        // written as projections, they are printed by the names all the same
        [
        [
        [
        ["g0", "g1", "g2"].map(|name| {
        ["g0", "g1", "siblings"].map(|name| {
        ["hidden", "written"].map(|name| {
        ["l1", "a1", "i2", "e5", "e6"].map(|name| {
        ["t", "u"].map(|name| (c.type_of(name, antt_terms::StackBudget::UNLIMITED)).expect(name))
        [goal(c, "g0").1, goal(c, "g1").1, goal(c, "g2").1]
        ]
        ]
        ]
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
        admitted(format!(
        admitted(format!(
        admitted(format!(
        admitted(format!("{PRE}{decls}\nu : ℕ\nu = k {given} (λ x. tg)\n"));
        again +=
        again +=
        again +=
        again +=
        again +=
        again +=
        again += &format!(
        again += &format!(
        again += &format!(
        again += &format!(
        again += &format!(
        again += &format!(
        again += &format!(
        again += &format!("\nback{k} : (a : ℕ) → ({result}) → {shown}\nback{k} a it = it\n");
        again += &format!("\nback{k} : (a : ℕ) → ({result}) → {shown}\nback{k} a it = it\n");
        again += &format!("\nc{k} : Id (Type 0) {ty} {printed}\nc{k} = refl\n");
        again += &format!("\nc{k} : Id (Type 0) {ty} {printed}\nc{k} = refl\n");
        again += &format!("\nc{k} : Id E {tree} {printed}\nc{k} = refl\n");
        again.push_str(&format!(
        again.push_str(&format!(
        again.push_str(&format!(
        again.push_str(&format!("\nabbrev back{k} : Type 1\nback{k} = {line}\n"));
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
        assert!(!printed.contains('_'), "in operator form: {ty}: {printed}");
        assert!(!printed.contains('_'), "in operator form: {ty}: {printed}");
        assert!(!said.contains("are identical"), "{said}");
        assert!(!said.contains("are identical"), "{said}");
        assert!(!said.contains("as printed shows"), "{said}");
        assert!(!said.contains("as printed shows"), "{said}");
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(context.contains("*' : ℕ  (not in scope)"), "{context}");
        assert!(kept.contains("𝓜.one"), "{kept}");
        assert!(printed.starts_with(&begins), "{printed}");
        assert!(refused.is_empty(), "{refused:?}");
        assert!(said.contains(&wanted), "{a}: {said}");
        assert!(said.contains(pattern), "{n}: {said}");
        assert!(said.ends_with(": `G1 {n = x} y`"), "{said}");
        assert!(said.iter().any(|m| m.contains(&requires)), "{said:?}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        assert_eq!(e.kind, EK::TypeMismatch);
        assert_eq!(goal(c, "named").1, "Same x (M.one * M.one)");
        assert_eq!(line("inside", "u :"), "u : Same (keep a b) (keep 0 b)");
        assert_eq!(line("levels", "v :"), "v : Wrapl (idl x)");
        assert_eq!(line("outside", "u :"), "u : Same (keep ℕ a b) a");
        assert_eq!(line("past", "u :"), "u : Same (on a 0) (on {A = ℕ} 0 a)");
        assert_eq!(of("early"), "Same (𝓜.mul a 𝓜.one) a");
        assert_eq!(of("late"), "Same (𝓜.mul a 𝓜.one) a");
        assert_eq!(of("part"), "Same 𝓝.one 𝓝.one");
        assert_eq!(printed, "Box.NoConfusion ff Two (box tt) (box tt) e");
        assert_eq!(shown(&text(&printed)), printed);
        assert_eq!(shown, "Same *' (M.one * M.one)", "{context}");
        assert_eq!(shown, expected, "{result}");
        assert_eq!(shown, expected, "{result}");
        assert_eq!(shown, expected, "{ty}");
        assert_eq!(shown, expected, "{ty}");
        assert_eq!(shown, expected, "{ty}");
        assert_eq!(shown, expected, "{ty}");
        assert_eq!(shown, expected, "{ty}");
        assert_eq!(shown, expected, "{ty}");
        assert_eq!(shown, expected, "{ty}");
        assert_eq!(shown, expected, "{ty}");
        assert_eq!(shown, expected, "{ty}");
        assert_eq!(shown, expected, "{ty}");
        assert_eq!(shown, expected, "{ty}");
        assert_eq!(shown, expected, "{ty}");
        assert_eq!(shown, expected, "{ty}");
        assert_eq!(shown, expected, "{ty}");
        assert_eq!(ty, one);
        bare * 2 > count,
        bare += usize::from(printed.matches('(').count() < tree.matches('(').count());
        crate::elab::read_again::BY_THE_RULE.set(true);
        d.errors[0].message.finding()
        d.goals[0].goal_text()
        e.message.finding()
        f(&check_file(&src, antt_terms::StackBudget::UNLIMITED))
        for (k, (.., ty)) in cases.iter().enumerate() {
        for (name, shown) in [
        for (name, shown) in [
        for (name, shown) in [
        for (name, shown) in [("field", "m ≤ m"), ("parameter", "a ≤ a")] {
        for (name, shown) in [("top", "m ≤ m"), ("outer", "a ≤ a"), ("inner", "a ⊔ b ≤ a")]
        for (name, signature) in [
        for (written, constructor) in [
        for a in below {
        for body in ["?h", &binding(row.1)] {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in c.decls.iter().filter(|d| d.name.starts_with("back")) {
        for name in [
        for name in ["goal", "pasted"] {
        for name in ["result", "computed", "component", "path", "ends"] {
        for name in ["unfolds", "unsolved", "late"] {
        for op in ["if◌then◌else◌", "◌⟨◌⟩◌"] {
        for op in ["if◌then◌else◌", "◌⟨◌⟩◌"] {
        for op in ["¬◌", "∼◌", "◌†", "◌‡", "⟦◌⟧"] {
        for op in ["¬◌", "◌†", "⟦◌⟧"] {
        for op in ["◌⊎◌", "◌⊞◌", "◌≈◌", "◌⊗◌", "◌⊘◌"] {
        for op in ["◌⊎◌", "◌⊞◌", "◌≈◌"] {
        for op in one {
        for op in two {
        for p in *proposed {
        format!(
        format!(
        format!("{PRE}{decls}\n{}", each.collect::<String>())
        if *read {
        if ["𝟙", "𝓜"].contains(binders) {
        let (_, row) = (c.table.rows().find(|(_, g)| g.name == "Both")).expect("Both");
        let (_, ty) = (line.and_then(|l| l.split_once(" : "))).expect("the line of `z`");
        let (a, b) = (pick(2 * k), pick(2 * k + 1));
        let (context, shown) = goal(c, "hinted");
        let (context, ty) = goal(c, "holed");
        let (telescope, result) = match binders.is_empty() {
        let (telescope, result) = match binders.is_empty() {
        let (telescope, result) = match ty.rsplit_once(" → ") {
        let (telescope, result) = match ty.rsplit_once(" → ") {
        let (telescope, result) = ty.rsplit_once(" → ").expect("a telescope");
        let (telescope, result) = ty.rsplit_once(" → ").expect("a telescope");
        let (telescope, result) = ty.rsplit_once(" → ").expect("a telescope");
        let (telescope, result) = ty.rsplit_once(" → ").expect("a telescope");
        let (telescope, result) = ty.rsplit_once(" → ").expect("a telescope");
        let (telescope, result) = ty.split_once(" → ").expect("a telescope");
        let (telescope, result) = ty.split_once(" → ").expect("a telescope");
        let (zero, one) = ("At (λ x. ℕ) {a = 0} k", "At (λ x. ℕ) {a = 1} k");
        let [len, boxed] = edits.map(|e| e.replace('▢', "ℕ"));
        let [more_k, more_h] = missing.map(|clause| clause.replace('…', "zero"));
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let again = format!(
        let again = format!("{PRE}{decls}\nu : ℕ\nu = {len} []\n\nb : Box\nb = {boxed} []\n");
        let again = format!("{PRE}{decls}\n{k}{more_k}\n\n{h}{more_h}\n");
        let app =
        let arrow = if binders.is_empty() { "" } else { " → " };
        let at = types.iter().position(|t| t == ty).expect(ty);
        let begins = format!("H {{T = Unit {{0}} → Type 0}} {argument}");
        let below = k - 1;
        let binders = ty.rsplit_once(" → ").map_or("", |(binders, _)| binders);
        let binders = ty.rsplit_once(" → ").map_or("", |(binders, _)| binders);
        let binders = ty.rsplit_once(" → ").map_or("", |(binders, _)| binders);
        let body = "(λ x. elim x as (λ _. ℕ) [ zero ↦ zero | suc n ↦ zero ])";
        let c = check_with(&app, "lib.App", &mut low, CheckOptions::on(stack));
        let c = check_with(app, "lib.App", &mut low, CheckOptions::on(stack));
        let c = crate::session::check_file(&src, stack);
        let context = shown(&decl.replace("TYPE", ty)).0;
        let context = with(text, |c| goal(c, "t").0);
        let d = c
        let d = c.decls.iter().find(|d| d.name == "again").expect("again");
        let d = c.decls.iter().find(|d| d.name == "bad").expect("bad");
        let d = c.decls.iter().find(|d| d.name == "bad").expect("bad");
        let d = c.decls.iter().find(|d| d.name == "e").expect("e");
        let d = c.decls.iter().find(|d| d.name == "f9").expect("f9");
        let d = c.decls.iter().find(|d| d.name == "g0").expect("g0");
        let d = c.decls.iter().find(|d| d.name == "n2").expect("n2");
        let d = c.decls.iter().find(|d| d.name == "r1").expect("r1");
        let d = c.decls.iter().find(|d| d.name == "sym").expect("sym");
        let d = c.lookup_written("t").expect("t");
        let decls = format!(
        let decls = format!(
        let decls = format!(
        let decls = format!(
        let dir = std::env::temp_dir().join(format!("antt-bound-anew-{}", std::process::id()));
        let e =
        let e = &d.errors[0];
        let e = &domains[(k * 31 + 7) % domains.len()];
        let e = (d.errors.iter().find(|e| e.kind == EK::TypeMismatch)).expect("a mismatch");
        let e = (d.errors.iter().find(|e| e.kind == EK::TypeMismatch)).expect("a mismatch");
        let each = texts.iter().map(|(name, before, after, proposed)| {
        let edits = with(&open, |c| {
        let given = group.replace('…', "zero");
        let given = group.replace('…', "zero");
        let given = group.replace('…', "ℕ");
        let h = format!("h : Bx → ℕ\nh (mk {zero_group} t) = zero\n");
        let k = format!("k : {{ {n} : ℕ }} → Tg {n} → ℕ\nk {zero_group} t = zero\n");
        let kept = goal(c, "kept").0;
        let line = (context.lines().map(str::trim)).find_map(|l| l.strip_prefix("x : "));
        let line = (context.lines().map(str::trim)).find_map(|l| l.strip_prefix("z ≔ "));
        let line = line.expect("the line of `x`");
        let line = |name: &str, of: &str| {
        let low = format!(
        let low = format!(
        let missing = with(&src, |c| {
        let mut low = MemoryModules([("lib.Low".to_string(), low)].into_iter().collect());
        let mut low = MemoryModules([("lib.Low".to_string(), low)].into_iter().collect());
        let mut trees = Vec::new();
        let mut trees = Vec::new();
        let mut trees = Vec::new();
        let notes = with(
        let of = |name: &str| goal(c, name).1;
        let open = format!("{PRE}{decls}\nu : ℕ\nu = len []\n\nb : Box\nb = box []\n");
        let plain = antt_text::print::Printer::of(&c.globals, stack).term(&[], ty);
        let primed = format!("Q (elim w as (λ x. Tw) [ mk {}' b ↦ b ])", row.1);
        let printed = line(&decl, "_");
        let printed = shown(&text("Box.NoConfusion ff Two (box tt) (box tt) e"));
        let printed = shown.strip_prefix("P ").expect("the goal is `P …`");
        let printed = shown.strip_prefix("Q ").expect("the goal is `Q …`");
        let printed = shown.strip_prefix("Q ").expect("the goal is `Q …`");
        let refused: Vec<_> = (c.decls.iter().filter(|d| !d.errors.is_empty()))
        let requires = format!("requires `d {LITERAL}`");
        let result = ty.strip_prefix("(a : ℕ) → ").expect("the first binder");
        let result = ty.strip_prefix("(a : ℕ) → ").expect("the first binder");
        let run = |clauses: &str| {
        let said = (d.goals[0].probe.as_ref()).and_then(|p| p.error.clone());
        let said = d.errors[0].message.finding();
        let said = e.message.finding();
        let said = e.message.finding();
        let said = e.message.finding();
        let said = first_error(
        let said = first_error(
        let said = first_error(&format!("{PRE}{decls}\nu : ℕ\nu = k (λ x. each x)\n"), "u");
        let said = said.expect("it does not fit");
        let said = with(&src, |c| {
        let said = with(&src, |c| {
        let said = |name: &str| {
        let said = |name| {
        let said: Vec<String> = d.errors.iter().map(|e| e.message.to_string()).collect();
        let src = format!(
        let src = format!(
        let src = format!("{PRE}{decls}\n{k}\n{h}");
        let stack = antt_terms::StackBudget::UNLIMITED;
        let stated = goal(c, "g").1;
        let stated = goal(c, "gl").1;
        let text = format!(
        let text = |ty: &str| {
        let ty = c.globals.def(d).expect("t").ty;
        let wanted = format!("bind it on the left of the clause, `f {group} … = …`");
        line(&decl, &printed);
        line.split("  (").next().unwrap_or(line).to_string()
        lines
        lines
        lines.contains("a : Foo x") && lines.contains("b : Foo y"),
        lines.contains("a : Foo {n = n} x") && lines.contains("b : Foo {n = m} y"),
        of("((x : X) × R x × (◌≈◌ X X))"),
        of("((◌≈◌ X X) × (x : X) × (R x))"),
        pad(240),
        pad(240),
        pad(500)
        pad(620),
        pre.push_str(&format!(
        printed,
        said.contains("`Over a a (λ p. On (suc (keep {A = ℕ} (p i))))`")
        said.contains("expected type `Big2 {A = Tg 0} (pd "),
        said.contains("this has type `Big2 {A = Tg 0} (pd "),
        said[0]
        said[0].contains("`λ x. S {A = ℕ} x x`") && said[0].contains("`K (λ x. S {A = 𝔹} x x)`"),
        said[1]
        said[1].contains("`g1 lib'`") && said[1].contains("`G2 0 (g1 lib)`"),
        said[2]
        said[2].contains("`S hh hh`") && said[2].contains("`(hh' : Tg 0) → G2 0 (S hh' hh')`"),
        said[3]
        said[3].contains("`h1 x` in the goal `G2 0 (f2 h1 x)`"),
        said[4]
        said[4].contains("`h1 x` in the goal `G2 0 (f3 h1 x)`"),
        shown,
        shown,
        shown,
        shown,
        shown.contains(".S1.sp a i") && !shown.contains("(S1.sp"),
        shown.starts_with("G {n = n} {A = ℕ → "),
        shown[0],
        shown[0], shown[1], shown[2]
        shown[0], shown[1], shown[2]
        shown[1],
        shown[2]
        shown[2],
        shown[at].clone()
        shown[n + 1]
        shown[n + 2]
        shown[n + 3]
        shown[n + 4]
        shown[n + 5]
        shown[n + 6]
        shown[n + 7]
        shown[n + 8],
        shown[n + 9]
        shown[n],
        src += &format!("\n  g{k} : {telescope} → {result}\n  g{k} {binders} = ?\n");
        src += &format!("\n  g{k} : {ty}\n  g{k} {binders} = ?\n");
        src += &format!("\n  g{k} {levels} : {ty}\n  g{k} {binders} = ?\n");
        src += &format!("\ng{k} : P {tree}\ng{k} = ?\n");
        src += &format!("\ng{k} : Q {ty}\ng{k} = ?\n");
        src += &format!("\ng{k} : Q {ty}\ng{k} = ?\n");
        src += &format!("\ng{k} : {telescope} → {result}\ng{k} {binders} = ?\n");
        src += &format!("\ng{k} : {telescope} → {ty}\ng{k} {binders} = ?\n");
        src += &format!("\ng{k} : {ty}\ng{k} a = ?\n");
        src += &format!("\ng{k} : {ty}\ng{k} a = ?\n");
        src += &format!("\ng{k} : {ty}\ng{k} {binders} = ?\n");
        src += &format!("\ng{k} : {ty}\ng{k} {binders} = ?\n");
        src += &format!("\ng{k} : {ty}\ng{k} {binders} = ?\n");
        src += &format!("\ng{k} : {ty}\ng{k} {binders} = ?\n");
        src += &format!("\ng{k} : {ty}\ng{k} {binders} = ?\n");
        src += &format!("\ng{k} {levels} : {ty}\ng{k} {binders} = ?\n");
        src += &format!("\ng{k} {levels} : {ty}\ng{k} {binders} = ?\n");
        src += &format!("\ng{k} {levels} : {ty}\ng{k} {binders} = ?\n");
        src += &format!("\ng{k} {{ℓ}} : {ty}\ng{k} {binders} = ?\n");
        src += &format!("\ng{k} {{ℓ}} : {ty}\ng{k} {binders} = ?\n");
        src.push_str(&format!("\ng{k} : {ty} → ℕ\ng{k} c x y u = ?\n"));
        src.push_str(&format!("\ng{k} : {ty} → ℕ\ng{k} {pats} u = ?\n"));
        src.push_str(&format!("\ng{k} : {ty} → ℕ\ng{k} {pats} u = ?\n"));
        src.push_str(&format!("\ng{k} : {ty}\ng{k} = λ C A f u. zero\n"));
        src.push_str(&format!("\ng{k} : {ty}\ng{k} {pats} = ?\n"));
        texts.map(|(name, ..)| {
        trees
        trees
        trees
        trees.push(match k % 3 {
        ty.to_string()
        types.extend([
        types.extend([
        types.extend([
        types.extend(around(product));
        use crate::session::{CheckOptions, MemoryModules, check_with};
        use crate::session::{CheckOptions, MemoryModules, check_with};
        with(
        with(&again, move |c| {
        with(&again, move |c| {
        with(&again, move |c| {
        with(&src, move |c| {
        with(&src, move |c| {
        with(src, move |c| {
        written,
        {
        |c| {
        |of: &str| format!("t : (r : R) (n : ℕ) → {of} → ℕ\nt r n y = let z : TYPE = lem y in ?\n");
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        })
        })
        })
        })
        })
        })
        });
        });
        });
        });
        });
        });
        });
        });
        });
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
    ("nay", "nay", "nay"),
    ("nay", "Prim", "nay as Prim"),
    ("Prim", "Prim", "Prim"),
    (d.goals[0].context_text(), stated.trim_end().to_string())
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
    .to_string();
    // (`rw` prints the two by one assignment of names, so the goal's own binder keeps off the item that the endpoint shows. Printed
    // (`u`: a binder whose type is a shorthand for the record's, which the shorthand's body tells)
    // (a `let`'s value is printed under the variables that stand before it, for a reader who has them all in view)
    // (a blank's argument would have no type as a λ)
    // (a function's text before its last clauses, and after them)
    // (a name that equals a name part of an operator is read as the part)
    // (a λ whose variables' records are found, and then, under as many names, one at a position whose type is a variable, for which the implicit argument stands)
    // (an operator's places all filled with `X` give one text several times)
    // (and one whose type is a shorthand for the record)
    // (each tree in prefix form, in parentheses unless it is the leaf)
    // (every place of every operator filled with `a`, the others with `X`)
    // (five bytes to a `pd`: the expected type's text fits the cap of some 4,000 bytes, and the found type's does not)
    // (One that shares its spelling with nobody, under a variable spelled like ITSELF, goes behind its type too; it was printed whole,
    // (so too where a LEVEL is open, as in the real prints: it was `loop {?ℓ0} i`)
    // (the blank stands twice in the term, in `{f = …}` and in the parameter that is not written, so it is bound once)
    // (The check can say no: with lines that `antt check` shows whole, the two lines do tell, and `n` and `m` are left out. A host that shows less of a text whole
    // (The control: no line brings an item under `Prim`, so the word is the prelude's qualifier alone. A pattern binds it like any other.)
    // (the goal's normal form is printed as the goal is, so it reads the same, and is not said beside it)
    // (the position's declared type is a variable, and the argument that stands for it tells which record the λ's variable is of)
    // (the scrutinee is of the context; the motive mentions the λ's variable)
    // (the telescope, which the clause binds; the result; the clause's binders; the goal)
    // (the λ stands after an implicit and an explicit argument; and a chain of fields under a λ)
    // (those of one layer are among them: each operand may be `X`)
    // (two arguments of one call: so both binders stand at one position, under as many names)
    // (two arguments side by side read like an application, the more so where an implicit argument between them is left out: the
    // (under a variable spelled like the type, the type's bare name is not what stands before the constructor's)
    // `(h : Tg (sz r)) → G2 0 (g1 h)`", under "The goal as printed shows that endpoint". A hypothesis is now shown as the call, so
    // `a : Foo x`, `b : Foo y` under two lines that were cut before `n` and `m`)
    // `rw` says so if the goal's TEXT shows what it looked for. (The two were printed apart, and the goal's own
    // a binder that the printed text itself shows
    // a closed operator on either side of the question; an operator of the product's own fixity
    // a name that the signature binds and the clause does not: the binding ends with the name too
    // a probe's verdict writes everything, as before
    // a λ that is an argument of a definition, of a field, of a data type or of a record type: the position's declared type tells which records its
    // apart they read `S hh hh` and `(hh : Tg 0) → G2 0 (S hh hh)`)
    // binder took the name that the other text gave to an unnamed induction hypothesis: "Looked for `g1 h` in the goal
    // cuts those lines before `n` and `m`, and then `a` and `b` read alike: `report::TextRoom` says so.)
    // here the binder with no name is a field that the pattern leaves as `_`.)
    // sentence asks for a PART of the goal, `antt_syntax::shows`. The second was so before this decision)
    // so where a line is cut only once it is filled in, when the declaration ends (as in `⊢ G a` under a cut line)
    // the note on an implicit argument that only the result type determines
    // the pattern of an `elim`'s case, as a refusal states it
    // the two sides of a refusal are held against each other, and are printed without the rule; nor is anything said of what they compute
    // the type of `x` in the context of `t`'s hole
    // three layers; a name that is used inside a bare component; a bare component before a named one
    // to, which is what they are
    // variables are of
    // where a text of the record is cut short, the part that tells may be what was cut: nothing is listed then (as in
    // which is not read. What is printed is what the signature writes.)
    // with the names bound the same texts, less the notes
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
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    again.push_str(&format!(
    again.push_str(&format!(
    again.push_str(&format!(
    again.push_str(&format!(
    again.push_str(&format!(
    again.push_str(&format!(
    again.push_str(&format!(
    again.push_str(&format!(
    again.push_str(&format!(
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
    assert!(!fits(&shown.replace("glue a i", "glue (suc a) i")));
    assert!(!said.contains("computed as far as they go"), "{head}");
    assert!(!said.contains("has `{A = Tg 0}"), "{head}");
    assert!(!short.contains(".map X Y f"), "{short}");
    assert!(!shown.contains(".map X Y f"), "{shown}");
    assert!((crate::report::SHOWN_CAP..crate::report::WHOLE_IN_TEXT).contains(&middling.len()));
    assert!(at_lines.contains("q : x ≡ y  (not in scope)"), "{at_lines}");
    assert!(context.ends_with("= ?0 y in b → b"), "{context}");
    assert!(d.errors.is_empty(), "{name}: {:?}", d.errors);
    assert!(fits(&shown));
    assert!(line(under_a_dimension, "").starts_with("L {T = Unit {0} → Type 0} "));
    assert!(refused.is_empty(), "{again}\n{refused:?}");
    assert!(refused.is_empty(), "{again}\n{refused:?}");
    assert!(refused.is_empty(), "{again}\n{refused:?}");
    assert!(refused.is_empty(), "{again}\n{refused:?}");
    assert!(refused.is_empty(), "{refused:?}");
    assert!(said.contains(antt_text::print::CUT_MARKER), "{head}");
    assert!(shown(value).0.contains("z ≔ λ x. k {u = x} :"));
    assert!(sym_lines.contains("p : x ≡ y"), "{sym_lines}");
    assert!(sym_lines.contains("x : A  (not in scope)"), "{sym_lines}");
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
    assert_eq!((plain(&at_lines), at_goal), (at_bound, at_goal_bound));
    assert_eq!((plain(&sym_lines), sym_goal), (sym_bound, sym_goal_bound));
    assert_eq!(again, shown);
    assert_eq!(antt_text::show::TIMES_LEVEL, crate::fixity::TIMES_LEVEL);
    assert_eq!(at_goal, "q i ≡ q i");
    assert_eq!(goal(row, kept, &binding("Prim")), kept);
    assert_eq!(goal(row, written, &binding("Prim")), kept);
    assert_eq!(hidden, "Hb (bx (λ x. Kw w (λ p. On (keep {A = ℕ} (p i)))))");
    assert_eq!(hidden, "λ low'. low");
    assert_eq!(lines, cases.map(|(_, printed)| printed));
    assert_eq!(matched, "Q₁ (elim N₁.low as (λ x. N₁) [ N₁.low ↦ low ])");
    assert_eq!(of("(((x : X) × R x) → X)"), "Q (((x : X) × R x) → X)");
    assert_eq!(of("((x : X) × (◌≈◌ (R x) X))"), "Q ((x : X) × R x ≈ X)");
    assert_eq!(of("((X × X) → X)"), "Q (X × X → X)");
    assert_eq!(of("((◌≈◌ X X) × X)"), "Q (X ≈ X × X)");
    assert_eq!(of("((⟦◌⟧ X) × X)"), "Q (⟦ X ⟧ × X)");
    assert_eq!(of("(X × (X × X))"), "Q (X × (X × X))");
    assert_eq!(of("(X × (◌≈◌ X (X × X)))"), "Q (X × X ≈ (X × X))");
    assert_eq!(of("(X × (◌⊎◌ X X))"), "Q (X × (X ⊎ X))");
    assert_eq!(of("(X × (◌⊗◌ X X))"), "Q (X × (X ⊗ X))");
    assert_eq!(of("(◌≈◌ X (X × X))"), "Q (X ≈ (X × X))");
    assert_eq!(of("(◌⊎◌ X (X × X))"), "Q (X ⊎ X × X)");
    assert_eq!(of("(◌⊗◌ (X × X) X)"), "Q ((X × X) ⊗ X)");
    assert_eq!(of("(◌⊗◌ X (X × X))"), "Q (X ⊗ X × X)");
    assert_eq!(of("(⟦◌⟧ (X × X))"), "Q (⟦ X × X ⟧)");
    assert_eq!(open_level, "Pk (keepL {?ℓ0} (loop i))");
    assert_eq!(printed, "ℕ [ 0 = 0 ↦ a ]");
    assert_eq!(shown(earlier).1, "H (g {u = tt {0}})");
    assert_eq!(shown, "Q₁ low");
    assert_eq!(shown, want);
    assert_eq!(shown, want);
    assert_eq!(shown, want);
    assert_eq!(shown[0], "Q (X ⊎ X → X)");
    assert_eq!(shown[0], "Same (m + n) m");
    assert_eq!(shown[0], cases[0].1);
    assert_eq!(shown[1], "Same (◌+◌ m n) m");
    assert_eq!(shown[1], cases[1].1);
    assert_eq!(shown[2], "Same (◌⊓◌ m m) m");
    assert_eq!(sym_goal, "y ≡ x");
    assert_eq!(whole, "Over a b (λ p. On (keep (p i)))");
    assert_eq!(with(&own, |c| goal(c, "g").1), "OnG {f = f} (G.gp a i)");
    at : A → Glued
    const DECLS: &str = "
    const DECLS: &str = "
    const DECLS: &str = "
    const DEEP: usize = 12;
    const LITERAL: &str = "record {g = λ {A} a. a}";
    const SHOWN: &str =
    const SHOWN: &str = "P (h (λ C X. C.id {X = X}))";
    const TWO: &str = "data Two : Type 0 where\n  ff tt : Two\n\n";
    first.dedup();
    first.extend(over(&["x".to_string()]));
    for ((name, _, _, proposed), said) in texts.iter().zip(&said) {
    for (a, group) in [
    for (a, group) in [
    for (a, group) in [("-A", "{ -A = …}"), ("!A", "{ !A = …}"), ("A", "{A = …}")] {
    for (a, group) in [("-a", "{ -a = …}"), ("a", "{a = …}")] {
    for (con, word, leaf) in BROUGHT_AND_BOUND_ANEW {
    for (decl, argument) in [
    for (k, ((levels, ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
    for (k, ((levels, ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
    for (k, ((levels, ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
    for (k, ((levels, ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
    for (k, ((telescope, result, binders, expected), shown)) in cases.iter().zip(&shown).enumerate()
    for (k, ((telescope, result, binders, expected), shown)) in cases.iter().zip(&shown).enumerate()
    for (k, ((ty, _), printed)) in cases.iter().zip(&shown).enumerate() {
    for (k, ((ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
    for (k, ((ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
    for (k, ((ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
    for (k, ((ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
    for (k, ((ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
    for (k, ((ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
    for (k, ((ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
    for (k, ((ty, binders, expected, read), shown)) in cases.iter().zip(&shown).enumerate() {
    for (k, ((ty, expected), shown)) in cases.iter().zip(&shown).enumerate() {
    for (k, ((ty, expected), shown)) in cases.iter().zip(&shown).enumerate() {
    for (k, ((ty, pats, _), printed)) in cases.iter().zip(&shown).enumerate() {
    for (k, ((ty, pats, _), printed)) in cases.iter().zip(&shown).enumerate() {
    for (k, (levels, ty, binders, _)) in cases.iter().enumerate() {
    for (k, (levels, ty, binders, _)) in cases.iter().enumerate() {
    for (k, (levels, ty, binders, _)) in cases.iter().enumerate() {
    for (k, (levels, ty, binders, _)) in cases.iter().enumerate() {
    for (k, (telescope, binders, ty)) in cases.iter().enumerate() {
    for (k, (telescope, result, binders, _)) in cases.iter().enumerate() {
    for (k, (telescope, result, binders, _)) in cases.iter().enumerate() {
    for (k, (tree, shown)) in trees.iter().zip(&shown).enumerate() {
    for (k, (ty, _)) in cases.iter().enumerate() {
    for (k, (ty, _)) in cases.iter().enumerate() {
    for (k, (ty, _)) in cases.iter().enumerate() {
    for (k, (ty, _)) in cases.iter().enumerate() {
    for (k, (ty, binders, ..)) in cases.iter().enumerate() {
    for (k, (ty, binders, _)) in cases.iter().enumerate() {
    for (k, (ty, binders, _)) in cases.iter().enumerate() {
    for (k, (ty, binders, _)) in cases.iter().enumerate() {
    for (k, (ty, binders, _)) in cases.iter().enumerate() {
    for (k, (ty, binders, _)) in cases.iter().enumerate() {
    for (k, (ty, binders, _)) in cases.iter().enumerate() {
    for (k, (ty, binders, _)) in cases.iter().enumerate() {
    for (k, (ty, pats, _)) in cases.iter().enumerate() {
    for (k, (ty, pats, _)) in cases.iter().enumerate() {
    for (k, (ty, pats, _)) in cases.iter().enumerate() {
    for (k, (ty, shown)) in types.iter().zip(&shown).enumerate() {
    for (k, (ty, shown)) in types.iter().zip(&shown).enumerate() {
    for (k, d) in domains.iter().enumerate() {
    for (k, line) in lines.iter().enumerate() {
    for (k, tree) in trees.iter().enumerate() {
    for (k, ty) in types.iter().enumerate() {
    for (k, ty) in types.iter().enumerate() {
    for (n, group) in [("-n", "{ -n = …}"), ("!n", "{ !n = …}"), ("n", "{n = …}")] {
    for (n, m, pattern) in [("-n", "m-", "mk { -n = m- } t"), ("n", "m", "mk {n = m} t")] {
    for (n, zero_group, suc_group) in [
    for d in around("X") {
    for data in [own, of_a_block] {
    for k in 0..300 {
    for k in 1..=DEEP {
    for product in [
    for row in BROUGHT_AND_BOUND_ANEW {
    for said in &said {
    gi : A → G f
    glued : {{x : A}} (p : P x) (y : A) → (i : 𝕀) → Glued [ i = 0 ↦ at x | i = 1 ↦ at y ]
    gp : (a : A) (i : 𝕀) → G f [ i = 0 ↦ gi a | i = 1 ↦ gi (f a) ]
    infix 50 ◌≤◌
    infixl 60 ◌⊔◌
    inner : (a b : A) → (a ⊔ b) ≤ a
    inner a b = ?
    join : {{X Y Z : Ob}} → Hom X Y → Hom Y Z → Hom X Z
    let (row, kept) = (
    let (shown, hidden, matched) = with(&src, |c| {
    let [(sym_bound, sym_goal_bound), (at_bound, at_goal_bound)] = shown(&bound);
    let [(sym_lines, sym_goal), (at_lines, at_goal)] = shown(&unbound);
    let [hidden, written] = with(&src, |c| {
    let [shown, short] = with(&format!("{PRE}{decls}"), |c| {
    let admitted = |src: String| {
    let admitted = |src: String| {
    let again = format!(
    let again = format!(
    let again = format!(
    let again = format!("{pre}\nagain : {binders} → Type 0\nagain n a b v i = {printed}\n");
    let again = format!("{pre}\ng : ℕ → ℕ\ng a = k a 0 (λ x. let y : {printed} = x in zero)\n");
    let again = with(&text("back", &shown), |c| goal(c, "back").1);
    let app = "from lib.Low use ℕ, zero, suc, 𝔹, Tg, ◌≡◌, g1, G2, S, K, lib', h1, f2, f3
    let app = format!(
    let applied = (1..DEEP).fold("(c.at x)".to_string(), |c, _| format!("({c}.at x)"));
    let around = |a: &str| -> Vec<String> {
    let at = "at : {A : Type 0} {x y : A} (q : x ≡ y) (i : 𝕀) → q i ≡ q i";
    let backs = format!("back : {shown}\nback = t\n\nback' : {short}\nback' = u\n");
    let big = "ℕ → ".repeat(2_500) + "ℕ";
    let binders = "(n : ℕ) (a b : ℕ) (v : Vq ℕ n) (i : 𝕀)";
    let binding = |word: &str| format!("let u : Tw = (let {word} : Tw = yea in {word}) in ?h");
    let blank = "t : Q (λ u. k {u = u}) → ℕ\nt y = let z = at y ?F in ?\n";
    let block = "
    let block = "mod _ (m : ℕ) where\n  w : {u : Unit {0}} → Type 0\n  w = Same m m\n\n  t : Q (λ u. w {u = u}) → ℕ\n  t y = let z : TYPE = lem y in ?\n";
    let bound = format!(
    let cases = [
    let cases = [
    let cases = [
    let cases = [
    let cases = [
    let cases = [
    let cases = [
    let cases = [
    let cases = [
    let cases = [
    let cases = [
    let cases = [
    let cases = [
    let cases = [
    let cases = [
    let cases = [
    let cases = [
    let cases = [
    let cases = [
    let cases = [
    let cases = [
    let cases = [
    let context = with(&format!("{PRE}{decls}\n{blank}"), last).expect("t");
    let count = trees.len();
    let count = types.len();
    let count = types.len();
    let cut = format!(
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let decls = "
    let decls = "
    let decls = "
    let decls = "
    let decls = "
    let decls = "
    let decls = "
    let decls = "
    let decls = "
    let decls = "
    let decls = "
    let decls = "
    let decls = "
    let decls = "
    let decls = "
    let decls = "
    let decls = "
    let decls = "
    let decls = "
    let decls = "
    let decls = "
    let domains = over(&operands);
    let earlier = "data Of (A : Type 0) (a : A) : Type 1 where\n\nrecord t : Type 1 where\n  g : {u : Unit {0}} → Unit {0} → Type 0\n  x : Of (H (g {u = tt})) ?\n";
    let far = (1..=12).map(|k| format!("\nabbrev Far{k} : Type 1\nFar{k} = Far{}\n", k - 1));
    let first_error = |src: &str, name: &'static str| {
    let fits = |print: &str| {
    let goal = |(con, word, leaf): (&str, &str, &str), ty: &str, body: &str| {
    let head = "
    let head = "
    let head: String = said.chars().take(400).collect();
    let hidden = format!(
    let in_a_block = format!(
    let last = |c: &Checked| c.decls.last().map(|d| d.goals[1].context_text());
    let late = format!(
    let line = |decl: &str, ty: &str| {
    let lines = with(&cut, |c| goal(c, "t").0);
    let lines = with(&cut.replace(&big, &middling), |c| goal(c, "t").0);
    let lines = with(&src, move |c| {
    let low = "pub data ℕ : Type 0 where
    let low = format!("pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n{decls}");
    let middling = "ℕ → ".repeat(800) + "ℕ";
    let mut again = DECLS.to_string();
    let mut again = DECLS.to_string();
    let mut again = DECLS.to_string();
    let mut again = format!("{PRE}{block}");
    let mut again = format!("{PRE}{decls}");
    let mut again = format!("{PRE}{decls}");
    let mut again = format!("{PRE}{decls}");
    let mut again = format!("{PRE}{decls}");
    let mut again = format!("{PRE}{decls}");
    let mut again = format!("{PRE}{decls}");
    let mut again = format!("{PRE}{decls}");
    let mut again = format!("{PRE}{decls}");
    let mut again = format!("{PRE}{decls}");
    let mut again = format!("{PRE}{decls}");
    let mut again = format!("{PRE}{decls}");
    let mut again = format!("{PRE}{head}").replace("early a = ?", "early a = early a");
    let mut again = format!("{PRE}{head}");
    let mut again = PRE.to_string();
    let mut again = pre;
    let mut again = pre;
    let mut again = pre;
    let mut again = pre;
    let mut again = pre;
    let mut bare = 0;
    let mut first = vec!["x".to_string()];
    let mut operands = vec!["X".to_string()];
    let mut pre = format!(
    let mut src = DECLS.to_string();
    let mut src = DECLS.to_string();
    let mut src = DECLS.to_string();
    let mut src = format!("{PRE}{block}");
    let mut src = format!("{PRE}{decls}");
    let mut src = format!("{PRE}{decls}");
    let mut src = format!("{PRE}{decls}");
    let mut src = format!("{PRE}{decls}");
    let mut src = format!("{PRE}{decls}");
    let mut src = format!("{PRE}{decls}");
    let mut src = format!("{PRE}{decls}");
    let mut src = format!("{PRE}{decls}");
    let mut src = format!("{PRE}{decls}");
    let mut src = format!("{PRE}{decls}");
    let mut src = format!("{PRE}{decls}");
    let mut src = format!("{PRE}{decls}");
    let mut src = format!("{PRE}{decls}");
    let mut src = format!("{PRE}{head}");
    let mut src = format!("{PRE}{head}");
    let mut src = pre.clone();
    let mut src = pre.clone();
    let mut src = pre.clone();
    let mut src = pre.clone();
    let mut src = pre.clone();
    let mut src = PRE.to_string();
    let mut trees = second.clone();
    let mut types = Vec::new();
    let mut types = Vec::new();
    let n = cases.len();
    let n = cases.len();
    let of = |ty: &str| {
    let of_a_block =
    let one = ["¬◌", "√◌", "◌†", "◌‡", "⟦◌⟧", "∇◌", "◌§"];
    let open_level = with(&text("?"), |c| {
    let over = |below: &[String]| -> Vec<String> {
    let over = |below: &[String]| -> Vec<String> {
    let own = "data Box {A : Type 0} (a : A) : Type 0 where\n  box : A → Box a\n\n";
    let own = format!(
    let pad = |n: usize| format!("({}zero{})", "pd (".repeat(n), ")".repeat(n));
    let pick = |k: usize| &second[(k * 7919 + 13) % second.len()];
    let plain = format!("c{}", ".before".repeat(DEEP));
    let plain = |lines: &str| lines.replace("  (not in scope)", "");
    let pre = format!(
    let pre = format!(
    let pre = format!(
    let pre = format!(
    let pre = format!(
    let pre = format!(
    let pre = format!("{pre}\nabbrev Far0 : Type 1\nFar0 = Cat\n") + &far.collect::<String>();
    let printed = with(
    let printed = with(&src, |c| goal(c, "shows").1);
    let probe = format!("{PRE}{decls}\n{sym}\nsym p = {{! p !}}\n");
    let refused = format!(
    let refused = with(&again, |c| {
    let refused = with(&again, |c| {
    let refused = with(&again, |c| {
    let refused = with(&again, |c| {
    let refused = with(&again, |c| {
    let said = antt_terms::with_large_stack(move |stack| {
    let said = antt_terms::with_large_stack(move |stack| {
    let said = with(&refused, |c| {
    let said = with(&src(false), move |c| {
    let second = over(&first);
    let shown = format!("(c{}){}", ".before".repeat(9), ".before".repeat(DEEP - 9));
    let shown = with(&hidden, |c| goal(c, "g").1);
    let shown = with(&late, |c| goal(c, "t2").1);
    let shown = with(&src, move |c| {
    let shown = with(&src, move |c| {
    let shown = with(&src, move |c| {
    let shown = with(&src, move |c| {
    let shown = with(&src, move |c| {
    let shown = with(&src, move |c| {
    let shown = with(&src, move |c| {
    let shown = with(&src, move |c| {
    let shown = with(&src, move |c| {
    let shown = with(&src, move |c| {
    let shown = with(&src, move |c| {
    let shown = with(&src, move |c| {
    let shown = with(&src, move |c| {
    let shown = with(&src, move |c| {
    let shown = with(&src, move |c| {
    let shown = with(&src, move |c| {
    let shown = with(&src, move |c| {
    let shown = with(&src, move |c| {
    let shown = with(&src, move |c| {
    let shown = with(&src, move |c| {
    let shown = with(&src, move |c| {
    let shown = with(&src, move |c| {
    let shown = with(&src, |c| ["g0", "g1", "g2"].map(|name| goal(c, name).1));
    let shown = with(&src, |c| [goal(c, "g").1, goal(c, "m").1]);
    let shown = with(&src, |c| {
    let shown = with(&src, |c| {
    let shown = with(&src, |c| {
    let shown = with(&text("?"), |c| {
    let shown = with(&text("a-path", written), |c| goal(c, "a-path").1);
    let shown = |decl: &str| with(&format!("{PRE}{decls}\n{decl}"), |c| goal(c, "t"));
    let shown = |src: &str| with(src, |c| ["sym", "at"].map(|name| goal(c, name)));
    let shown = |text: &str| {
    let siblings = "Beside ((p : D0) → Same (p.pick zero zero) zero) ((p : Tac) → Same (p.comp zero zero) zero)";
    let src = "\
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!("{PRE}\nabbrev t : (x : ℕ) → Same x x → ℕ\nt x s = x\n");
    let src = src.to_string();
    let src = |filled: bool| {
    let stated = ty.split("  (unfolded").next().expect("a first part");
    let sym = "sym : {A : Type 0} {x y : A} → x ≡ y → y ≡ x";
    let text = |filling: &str| {
    let text = |name: &str, ty: &str| {
    let texts: [(&str, &str, &str, &[&str]); 10] = [
    let top =
    let two = ["◌+◌", "◌∸◌", "◌*◌", "◌∷◌", "◌≈◌"];
    let ty = d.goals[0].goal_text();
    let unbound = format!("{PRE}{decls}\n{sym}\nsym p = ?\n\n{at}\nat _ i = ?\n");
    let under_a_dimension = "t : Q (λ u. k {u = u}) → ℕ\nt y = let z = along y in ?\n";
    let value =
    let want: Vec<&str> = (cases.iter().map(|(_, _, printed)| *printed))
    let want: Vec<&str> = cases.iter().map(|(_, _, printed)| *printed).collect();
    let want: Vec<&str> = cases.iter().map(|(_, _, printed)| *printed).collect();
    let whole = with(&src, |c| {
    let written =
    let written = "Q (elim w [ mk _ b ↦ b ])";
    li : A → L f
    lp : (a : A) (i : 𝕀) → L f [ i = 0 ↦ li a | i = 1 ↦ li (f a) ]
    onG : OnG x
    onL : OnL x
    onS : OnS x
    operands.dedup();
    operands.extend(over(&["X".to_string()]));
    parameter : (a : A) → a ≤ a
    parameter a = ?
    s0 : A → S1 f
    sp : (a : A) (i : 𝕀) → S1 f [ i = 0 ↦ s0 a | i = 1 ↦ s0 (f a) ]
    sp : (i : 𝕀) → S2 [ i = 0 ↦ t0 | i = 1 ↦ t0 ]
    src += "\n  kept : M → M → ℕ\n  kept = λ a. let y : M = 𝟙 in λ 𝟙. ?\n";
    src += "\ninfixl 5 ◌then◌\n◌then◌ : ℕ → ℕ → ℕ\na then b = a\n";
    src += "\nlate : (M : Type 0) (𝓜 : Mag M) (a : M) → Same (𝓜.mul a 𝓜.one) a\nlate M 𝓜 a = ?\n";
    src += "\nmod _ (𝓝 : Mag ℕ) where\n  open 𝓝 use one as then\n\n  part : Same 𝓝.one 𝓝.one\n  part = ?\n";
    src.push_str(
    src.push_str("\nbound-short : ((K : Kitty) (A : K.Ob) (f : K.Hom A A) → Same (K.comp f f) f) → ℕ\nbound-short u = ?\n");
    src.push_str("\ndata Wraps : ((C : Cat) (X : C.Ob) → C.Hom X X) → Type 1 where\n  wraps : (f : (C : Cat) (X : C.Ob) → C.Hom X X) → Wraps f\n\nan-index : Wraps (λ C X. C.id {X = X}) → ℕ\nan-index u = ?\n");
    src.push_str("\nLater : {A : Type 0} → A → ((C : Cat) (X : C.Ob) → C.Hom X X) → Type 0\nLater a f = ℕ\n\nlater : Later {A = ℕ} zero (λ C X. C.id {X = X}) → ℕ\nlater u = ?\n");
    src.push_str("\nrecord Asks : Type 1 where\n  asks : ((C : Cat) (X : C.Ob) → C.Hom X X) → Type 0\n\na-fields-argument : (a : Asks) → a.asks (λ C X. C.id {X = X}) → ℕ\na-fields-argument a u = ?\n");
    src.push_str("\nrecord Deep : Type 1 where\n  before : Picks\n\ndata Wrap₂ : (Deep → ℕ) → Type 1 where\n  wrap₂ : (f : Deep → ℕ) → Wrap₂ f\n\na-chain : (m : ℕ) → Wrap₂ (λ r. r.before.pick m m) → ℕ\na-chain m u = ?\n");
    src.push_str("\nrecord Keeps (f : (C : Cat) (X : C.Ob) → C.Hom X X) : Type 0 where\n  kept : ℕ\n\na-parameter : Keeps (λ C X. C.id {X = X}) → ℕ\na-parameter u = ?\n");
    src.push_str("\nTakes : ((C : Cat) (X : C.Ob) → C.Hom X X) → Type 0\nTakes f = ℕ\n\nan-argument : Takes (λ C X. C.id {X = X}) → ℕ\nan-argument u = ?\n");
    src.push_str("\nThen : ((C : Cat) (X : C.Ob) → C.Hom X X) → {A : Type 1} → A → Type 0\nThen f a = ℕ\n\nthen-none : Then (λ C X. C.id {X = X}) {A = (C : Tac) → ℕ → ℕ} (λ C n. C.comp n n) → ℕ\nthen-none u = ?\n");
    src.push_str("\nunder-a-λ : Same₁ {A = (C : Cat) (X : C.Ob) → C.Hom X X} (λ C X. C.id {X = X}) (λ C X. C.id {X = X}) → ℕ\nunder-a-λ u = ?\n");
    src.push_str(&format!("\nsiblings : {siblings} → ℕ\nsiblings u = ?\n"));
    super::with_large_stack(move |_| {
    t0 : S2
    types.dedup();
    types.extend(
    types.sort();
    under : Under
    use crate::session::{Cache, CheckOptions, MemoryModules, check_with};
    use crate::session::{CheckOptions, MemoryModules, check_with};
    with(&again, |c| {
    with(&again, |c| {
    with(&again, |c| {
    with(&again, |c| {
    with(&again, |c| {
    with(&again, |c| {
    with(&again, |c| {
    with(&again, |c| {
    with(&again, |c| {
    with(&again, |c| {
    with(&again, |c| {
    with(&again, |c| {
    with(&again, |c| {
    with(&again, |c| {
    with(&again, |c| {
    with(&again, |c| {
    with(&again, |c| {
    with(&again, |c| {
    with(&again, |c| {
    with(&again, |c| {
    with(&again, |c| {
    with(&again, |c| {
    with(&again, |c| {
    with(&format!("{PRE}{decls}\n{backs}"), |c| {
    with(&in_a_block, |c| {
    with(&probe, |c| {
    with(&src(true), move |c| {
    with(&src, move |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(PRE, |c| {
    with(src, |c| {
    {
    {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    ◌+◌∶◌ : ℕ → ℕ → ℕ → ℕ
    ◌+◌∶◌ a b c = a
  -f : ℕ
  [] : List A
  a : ℕ
  a : ℕ
  a ⊢ b = a ≤ b
  aa bb : Tw
  abbrev ◌⊢◌ : A → A → Type 0
  along : Along x
  around : (i : 𝕀) → Ring [ i = 0 ↦ pt | i = 1 ↦ pt ]
  around : Around x
  at : ℕ → Cat
  at' : At' x
  b : ℕ
  b : ℕ
  b0 : S
  b1 : S
  both : Mag M
  both = 𝓣.right
  box : {{ {a} : Type 0 }} → List {a} → Box
  boxed : A → Boxed A
  bx : A → Bx A
  c : ℕ
  c : ℕ
  car : Type 0
  comp : {{P : Type 0}} → P → ℕ → P
  comp : {{P : Type 0}} → P → ℕ → P
  comp : {{X Y Z : Ob}} → Hom X Y → Hom Y Z → Hom X Z
  comp : {{X Y Z : Ob}} → Hom X Y → Hom Y Z → Hom X Z
  comp : {{X Y Z : Ob}} → Hom X Y → Hom Y Z → Hom X Z
  comp : {{X Y Z : Ob}} → Hom X Y → Hom Y Z → Hom X Z
  comp : {{X Y Z : Ob}} → Hom X Y → Hom Y Z → Hom X Z
  cons : A → List A → List A
  d : Rc → H
  data G (f : A → A) : Type 0 where
  data Glued : Type 0 where
  data L {ℓ} (f : A → A) : Type ℓ where
  data OnG {f : A → A} (x : G f) : Type 0 where
  data OnL {ℓ} {f : A → A} (x : L {ℓ} f) : Type 0 where
  data OnS {f : A → A} (x : S1 f) : Type 0 where
  data S1 (f : A → A) : Type 0 where
  data S2 : Type 0 where
  data Under : Type 0 where
  dd : (x : Tw) → Dd
  e : H
  early : (a : M) → Same (𝓜.mul a 𝓜.one) a
  early a = ?
  ee : Dd
  f : {u : Unit {0}} → Type 0
  fam : Line a b → Type 0
  fam : {{ {n} : ℕ }} → ((x : ℕ) → Tg {n}) → Fam
  ff tt : Two
  field : (m : ℕ) → m ≤ m
  field m = ?
  free : (kept : Tw) → Dc Tw → Wr
  fst : Cat
  fst : Rc
  fz : (n : ℕ) → Fin (suc n)
  g : {{A : Type 0}} → A → A
  g- : ℕ
  glue : (a : A) (i : 𝕀) → Glued A f [ i = 0 ↦ inj a | i = 1 ↦ inj (f a) ]
  glue : (a : A) (i : 𝕀) → Glued A f [ i = 0 ↦ inj a | i = 1 ↦ inj (f a) ]
  good : Good F
  held : {{B : Type 0}} → B → B
  hides b = λ i. a
  hinted : Fam M
  hinted = λ _. ?
  hold : (Ways a b → ℕ) → Hold a b
  holds : Holds X
  holds : Holds X
  Hom : Ob → Ob → Type 0
  Hom : Ob → Ob → Type 0
  Hom : Ob → Ob → Type 0
  Hom : Ob → Ob → Type 0
  Hom : Ob → Ob → Type 0
  Hom : Ob → Ob → Type 0
  Hom : Ob → Ob → Type 0
  Hom : Ob → Ob → Type 0
  hp : (help : Tw) → Dc Tw → Hp
  ia : (nay : Tw) → (kept : Tw) → Ix aa
  ib : Ix bb
  id : {{X : Ob}} → Hom X X
  id : {{X : Ob}} → Hom X X
  id : {{X : Ob}} → Hom X X
  id : {{X : Ob}} → Hom X X
  if◌then◌else◌ ◌⟨◌⟩◌ : E → E → E → E
  inblock a b = x₀
  infix 30 ◌≤◌
  infix 40 ◌⊢◌
  infix 50 ◌≤◌
  infix 50 ◌≤◌ ◌≤'◌
  infixl 60 ◌⊔◌
  infixl 7 ◌*◌
  infixl 7 ◌*◌
  infixl 7 ◌∙◌
  infixl 7 ◌▹◌
  inj : A → Glued A f
  inj : A → Glued A f
  inside : (a : ℕ) (b : B) → Same (keep a b) (keep zero b) → ℕ
  inside : (x y : A) (p : P x) (i : 𝕀) → Same {{A = Glued}} (glued p y i) (glued p y i)
  inside a b u = ?
  inside x y p i = ?
  is : (n : ℕ) → Is n
  item : Tg n → Type 0
  item y = ℕ
  keep : {{A : Type 0}} → A → B → A
  keep a b = a
  le : ℕ → ℕ → Type 0
  left : Mag M
  lift : Lift
  loop : (i : 𝕀) → Ring [ i = 0 ↦ spot | i = 1 ↦ spot ]
  low : N₁
  low : N₂
  lower : A
  lp : (i : 𝕀) → S [ i = 0 ↦ b0 | i = 1 ↦ b1 ]
  lv : (ℓ : Tw) → Dc Tw → Lv
  map : {X Y : 𝒞.Ob} → 𝒞.Hom X Y → 𝒞.Hom X Y
  mk : (hl : Tg n) → W n hl → P n
  mk : (x : Tg n) → W n x → P n
  mk : {{ {n} : ℕ }} → Tg {n} → Bx
  mk : {{ {n} : ℕ }} → Tg {n} → Bx
  mod _ (A : Type 0) (◌≤◌ : A → A → Type 0) where
  mod _ (◌⊔◌ : A → A → A) where
  mul : A → A → A
  mul : M → M → M
  named : Fam M
  named = λ x. ?
  nay : A → Dc A
  nil : Vec
  Ob : Type 0
  Ob : Type 0
  Ob : Type 0
  Ob : Type 0
  Ob : Type 0
  Ob : Type 0
  Ob : Type 0
  Ob : Type 0
  Ob : Type 0
  on : On n
  on : On n
  on : On n
  one : A
  one : M
  onFamily : OnFamily p
  onLine : OnLine p
  onLines : OnLines f
  onSquare : OnSquare s
  op : (x : Ob) → {m : ℕ} → P m → Ob
  open both use mul as ◌∙◌
  open flip 𝓜 use mul as ◌▹◌
  open M use mul as ◌*◌
  open 𝓜 use mul as ◌*◌, one as 𝟙
  open 𝓞 use le as ◌≤◌
  open 𝓣.left use mul as ◌⋆◌, one
  outer : (a : A) → a ≤ a
  outer a = ?
  own : (nay : Tw) → Dc Tw → Wr
  p : (n : ℕ) → P n
  pick : {{A : Type 0}} → A → A → A
  pick : {{A : Type 0}} → A → A → A
  pick : {{A : Type 0}} → A → A → A
  pnt : car
  point : Circle
  pos neg : ℕ → Sign
  pre : (refl : Tw) → Dc Tw → Wr
  pt : Ring
  pt2 : Pt2 A a
  pub hides : {n : ℕ} → P n → Path (P _) a a
  pub inblock : (a : X) → {m : ℕ} → P m → X
  q₁ : Q₁ n
  record Within (Hom : Ob → Ob → Type 0) : Type 0 where
  right : Mag M
  ring : (i : 𝕀) → Ring [ i = 0 ↦ spot | i = 1 ↦ spot ]
  round : (i : 𝕀) → Circle [ i = 0 ↦ point | i = 1 ↦ point ]
  snd : Cat
  snd : ℕ
  spot : Ring
  spot : Ring
  step : (n : ℕ) → Line n n → Steps n → Steps (suc n)
  stop : Steps zero
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  tag : Tag n
  tg : Tg n
  tg : Tg n
  tg : Tg n
  tg : Tg n
  tg : Tg n
  tg : Tg n
  tg : Tg n
  tg : Tg n
  tg : Tg n
  tg : Tg n
  then : {{X Y Z : Ob}} → Hom X Y → Hom Y Z → Hom X Z
  told : {u : Unit {0}} → ℕ × ℕ
  tr : TR R
  trm : TRm r
  tt : Other
  tt ff : 𝔹
  two : (x : Tw) → (x : Tw) → Pr
  unit : {{X : Ob}} → Hom X X
  unit : {{X : Ob}} → Hom X X
  up : A → Up A
  val : A
  vcons : {n : ℕ} → ℕ → Vec n → Vec (suc n)
  vcons : {{n : ℕ}} → A → Vq A n → Vq A (suc n)
  vnil : Vec zero
  vnil : Vq A zero
  vswap : {{n : ℕ}} (a b : A) (v : Vq A n) → (i : 𝕀) → Vq A (suc (suc n)) [ i = 0 ↦ vcons {{n = suc n}} a (vcons {{n = n}} b v) | i = 1 ↦ vcons {{n = suc n}} b (vcons {{n = n}} a v) ]
  w : W n y
  w : W n y
  w0 : Ways a b
  w0 : Ways a b
  w1 : Line a b → Ways a b
  w1 : Line a b → Ways a b
  w2 : (ℕ → Line a b) → Ways a b → Ways a b
  where
  ww : Dd → Dd → Ww
  x : E
  x' : Pr
  yea : A → Dc A
  zero : ℕ
  zero : ℕ
  zero : ℕ
  ¬◌ √◌ ◌† ◌‡ ⟦◌⟧ ∇◌ ◌§ : E → E
  ◌+◌ ◌∸◌ ◌*◌ ◌∷◌ ◌≈◌ : E → E → E
  ◌∷◌ : ℕ → Vec → Vec
  ◌⊩◌ : A → A → Type 0
  ◌⊩◌ a b = a ≤ b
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
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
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
//! `crates/antt/tests/printed_types_read_back.rs`.
//! How an implicit argument is printed for a reader of the surface language: written `{x = t}`, or left out
//! read alike in one context are definitionally equal, but for what an introduction form has from the type that is expected of it.
//! That what is printed reads back to the term that was printed is tested over whole libraries in
//! where a printed argument determines it exactly; and a head's level arguments likewise. So two terms that
/// "write … at that …", where the only value for one would use a variable that is not in scope for it. The group is taken as it is
/// (`antt_text::copy::known`). The print is put back, and is read.
/// `A`, so its name does not say which variable it is. Where it stands only in what is left out, levels and a path's ends are still
/// `antt type` ([`crate::session::Checked::type_of`]) prints a definition's declared type with its signature's braces, so that the reader sees how
/// `antt type` writes a field's implicit arguments in braces also where the record's value is a definition's call: which record that is of is
/// `incr::probe_tests::as_a_pattern_reads_it_the_header_brings_what_the_group_binds_too`. A refused group has no record.)
/// `q @ i ⟨x, y⟩`.) A message stays as it was: it has no lines above it.
/// `refl`. The trees of two layers over fourteen operators: infix to the left (two of one level, one tighter), to the right and to
/// `s : Set α`, with `Set α = α → hProp` and `hProp = (P : Type ℓ) × …`. Not through one that drops the level, one that is abstract,
/// `vproj` is printed as one writes it, `vproj r v e`, where the text of `v` fixes its type; and the equivalence of a `V` type stands where the
/// `{-` opens a block comment and `-}` closes one, `{!` and `!}` a probe, and a name may begin or end with `-` or `!`: a space keeps the
/// `{A = Tg 0} (pd …`", of an argument that the two types share; and said the same again "computed as far as they go".)
/// `ℕ → [ 0 = 1 ] → Type ℓ` is one type for every `ℓ`. The level is written under a face that can hold too: that is the rule's price.
/// a `where` block shares a part with it. So does an operator that is a variable.
/// A binder that no text names, whose hint is a name part of an operator that an `open` line brought, is primed, as one is whose hint is
/// A call that stops just before an implicit argument is written under a λ. Bare, antt would fill the argument in, and read another statement.
/// A constructor tells its type if its data type has no parameter, no level parameter and no index: an implicit
/// A constructor whose spelling another data type shares is printed by its own name. A binder of that spelling
/// a constructor's field goes by the constructor's declaration, though nothing tells the type of the whole.
/// A definition that antt derives for a data type takes the type's parameters as the type does: an implicit one as an implicit argument. It is printed so too. It has no
/// A field of a value that an `open` line opened is printed by the name that the line gave it, and in operator form if that name is
/// A field's implicit arguments are printed as implicit ones however many fields lie between the field and the variable that tells the record, applied
/// A field's implicit arguments are printed as implicit ones in the lines of a check's report too, also where the record's value is a definition's call or a
/// A function of dimensions tells what its body tells, at a position that is declared to take one, and so does a path applied to
/// A goal's normal form is said beside it only if something that the reader sees has unfolded. Here the type and its normal form differ in
/// A goal's record holds a kept value against its line's type, and a face's value against the goal, so a record literal there binds its field's implicit position in braces, as antt
/// A level is told also through a definition that unfolds everywhere, where it stands bare at a rigid place of the body:
/// a message do. (Until then those three printed `C.comp A A A f f`, which antt does not read.)
/// A message that mentions an implicit binder in braces keeps the brace from a `-` or a `!` at either end of the name: `{-` would open a comment
/// A parameter of a `mod _` block that is an operator is printed in operator form inside the block, if the block has a fixity line for it
/// A path constructor's implicit field is printed as an implicit one, as a point constructor's is. The printed type
/// A proposed clause or case gives no variable a name that a pattern there would not bind: that of a constructor of the module's own or of the
/// A record field's implicit arguments are printed as implicit ones, `{x = t}`. The kernel's `r.f` names no record, so this holds where the text tells which record `r` is of: a variable
/// A refusal knows the record of a field of what a variable gives, as a goal does, in a side as quoted and as computed.
/// A refusal's two sides, and a goal beside a hypothesis, that differ in such an argument alone.
/// A subtype at a constant dimension is printed as one writes it. Its cofibration is kept as it was written, `0 = 0 ∨ 0 = 1`, and of its
/// A term that is shown because it did NOT pass its check has every implicit argument written. That `y`'s type fixes `n` is a fact
/// A variable that stands only in what is not written needs no name. The clauses below do not name the implicit
/// A variable that the reader cannot write tells nothing: its name is the display's own. (By the rule without that clause, and before
/// A variable whose type was a metavariable when it was bound: `λ C.` against `?B → ℕ`. By the time a goal or a refusal is printed the metavariable is solved, and the
/// A λ's own variable, where the λ is an argument of a variable of the goal's context. The context's line has the variable's whole type, so the place's type is known, and with it
/// about two seconds: the shapes are few, and what may go wrong is a pair of them.
/// about well-typed terms: here `rw`'s motive is `λ x. G1 {n = x} y` with `y : Tg a`, and by the rule it would read `λ x. G1 y`, which
/// above, all the record's texts go by one assignment of names, and no two lines share a name. So a goal reads alike whether or not the
/// again, and is the type that was printed.
/// again, and is the type that was printed.
/// again, and is the type that was printed.
/// An application of an operator is printed in operator form, case by case. Each printed type is then read
/// an implicit argument that both leave out, `{A = Foo x}` and `{A = ℕ}`. `x` is the variable of a λ that stands in a constructor's
/// an operator with a fixity, case by case. Each printed type is then read again where it was printed, and is
/// An operator's application stands bare before an arrow, which binds looser than every operator, and the text is read back as the type
/// and `{!` a probe in the file of a reader who copies it (`names::braces`).
/// And for the advice of two refusals: "give it as …", where something needs a type that an implicit argument has not determined yet, and
/// And for the clauses that the clause compiler proposes: a missing clause that writes out an implicit argument, or a constructor's
/// and is admitted.
/// and the same with the first component named.
/// argument is given to it: of two of one name the inner is renamed only if it would hide a use of the outer, and an explicit binder of that spelling is. A Π in a binder's own type, or in
/// argument that it determines is left out, and an operator then stands in its places. A closed number does not, since it is printed as a
/// as one writes them. Each printed type is then read again, and is the type that it was printed from.
/// at a dimension, of a tuple's component and of an element of a subtype; and where the variable's type is a definition's call that stands for such a type.
/// back, and is admitted.
/// binder whose type is a shorthand for the record type. Each line here is the type of the constant that holds an abstract definition's body, which is the definition's own. It is then put back,
/// block shares is written behind its type's bare name (it was `lib.M.G.gp`, which is not read). Each printed
/// brace from it. Pasted back, `{-n = 0}` and `{!n = 0}` stopped the whole file, and `{-a = x-}` would have been read as nothing at all.
/// but this has type `G1 x`". `search` takes no unnamed binder as a hypothesis,
/// clause binds the signature's implicit arguments. (It read `p : ◌≡◌ {A = A} x y` ⊢ `◌≡◌ {A = A} y x`, and a path at a dimension
/// comment, and `Up {-ℓ} ℕ` as one that nothing closes. (`Up`'s level is written: only its result names it.)
/// control: an `abbrev` that is written is seen to unfold.
/// dimensions. Each printed type is then read again, and is the type that was printed.
/// Each proposal is looked for in what is printed; then it is added with its `?` filled, and all is admitted.
/// Each row: a constructor, the name of `mk`'s field (the word that the header brings the constructor under), and the header's leaf. `Prim` is the
/// else in the declaration, a goal showed `mk nay b ↦ b`, and pasted that is refused, "no case for 1 constructor". The
/// Every print of a declaration's report shows a field's implicit arguments in one way: a goal's type as it
/// explicit place. Each printed type is then read again, and is the type that was printed.
/// faces the one that holds is left, `0 = 0`: the two are spelled differently, and are one cofibration. The print is read again as the type of
/// field, so its type is not fixed, and the λ after it types its binder in the normal form alone: the two texts differ
/// goal is pasted in the type's place, and gives itself.
/// Here the one or the other holds the variable of a λ that stands in a constructor's field, which is no such place: what
/// hole's type is taken. So it is with whatever else is read by such a variable's type: a field of what the function gives, a record literal that is its argument, a field of a path
/// How a face's proof, a partial element, `in_s`, `out_s`, `hcom` and a path type over a line of types are printed:
/// How a head's level arguments are printed: left out where the arguments of the application determine each of
/// How a path applied to a dimension is printed: as one writes it, `p i`. Each printed type is then read
/// How a path constructor is printed: as one writes it, without the level arguments and the parameters of its data
/// How an abstraction over dimensions is printed: as one writes it, `λ i. t`. Each printed type is then read
/// How the extension type, a system, a partial element's type and a subtype are printed: as one writes them. Each
/// implicit argument: `keep (p i)` where the binder of `p` counts as typed, so that `p i` tells it, and `keep {A = ℕ} (p i)` where not. Each
/// implicit at the use. Now each of the two terms shows it.
/// implicit field. Each is taken as it is printed, its `?` filled, and added to the function: all is admitted.
/// in `keep {A = ℕ} (p i)` and `keep (p i)`. The
/// In a GOAL's RECORD such a variable does tell, if the record lists it with its type: the line stands right
/// interval.
/// is a well-typed family.
/// is given another name, so it does not hide it. Where no type is expected it stays behind its type. The printed types are then read again.
/// is then put back as a definition's body, and is admitted. (Printed like an explicit one, `vswap n a b v i`, antt takes it for a call
/// item `lib'` that the other text shows.
/// left out of the text that it is held against either, nor of the two normal forms. (With the found side alone
/// left out. Each printed type is then read again, and is the type that was printed.
/// level, to the right and to the left. Each tree of one layer stands as each component of a product of two and of three; a
/// neither side; a loose and a tight prefix operator, a tight and a loose postfix one, and one of each that has the very fixity of
/// No level is told from under a face. Where the face never holds,
/// Nor that of a constructor that the file's header brings, also where the declaration itself binds the same spelling somewhere, `let nay … in …`: from
/// not read). The goal pasted back as its hole's type is taken. So it is where the solution is another metavariable, solved in its turn: `same C D` solves one of the
/// Nothing is left out of a text that is cut at its cap, since the cut may have taken away the argument that tells. Then nothing is
/// numeral, which waits to be told; nor does a constructor of any other data type. Each printed type is then read again, and is the type that was printed.
/// of the context, a binder that shows its type, a field of such a value, a definition's call. Each printed type is then put
/// one and a dimension stand before the operator, so that it is not the block's first variable. The place lies in a block within the block.
/// One more piece of advice: how an implicit argument is given that only the result type determines. Written as it is printed, it is admitted.
/// only word under which a line can bring an item while it is also a qualifier's first segment.
/// operators are data types, so two types are equal only if they are the same tree: looser than `×`, tighter, and of its own
/// or it needs none, and so is a definition of the block for which the block has one. Case by case; each printed type is then read again in the same block, and is
/// or not. And of two binders that stand at one place in the printed text, one after
/// or one in whose body the level stands under a function by cases. Each printed type is then read again, and is the type that was printed.
/// parameters and the type has more of its own (it was a known fault: `gp f a i`). One whose spelling another data type of the
/// pasted. The test runs a parameter of the type itself and one of a `mod _` block.
/// place filled at a time. And three hundred trees of three layers, drawn by a fixed rule.
/// prelude's, of the `where`-bound function whose clause it is, or of a level parameter. Such a variable is written `_`. A field's name that nothing else is
/// print is pasted at its own hole; so is one with another field, which must not fit. `gl`: so too where a level is not yet known.
/// printed type is then read again, and is the type that was printed.
/// printed type is then read again, and is the type that was printed. The rule holds in a goal's record alone: a refusal's two sides are
/// printed without it. (So is a term that `rw` looked for beside its goal: [`a_lambdas_variable_and_a_primed_variable_tell_nothing`].)
/// printed, its `…` filled, and written after the head: all is admitted.
/// printed, its slot filled, and put back: all is admitted. Unspaced, `len {-A = ℕ} []` stopped the whole file.
/// product stands at each place of each operator, before and after an arrow, and as a component of a product, on either side;
/// projection function, and of an item of a `mod _` block, whose own parameters come first. An implicit binder keeps its declared name, by which an
/// reads it. So do the texts that are printed again once a `_` in them is solved, after the hole was met. In a refusal
/// record at the head of its solution tells a field's implicit arguments (once both printed `C.comp A A A f f`, which antt does
/// row of its own, so the positions are its data type's: with the parameter printed as a plain argument, `Box.NoConfusion Two ff …`, the print was refused when
/// show its variable's type: `rw` looks for `λ x. S x x` in `K (λ x. S x x)`, at two types. And a binder of the goal takes the
/// Signatures that make two different terms read alike under a rule that asks only
/// so here a blank is solved by each.)
/// So too for the binder of an `elim`'s case in a printed term, whose name antt picks: under the same header, and with the spelling bound somewhere
/// So too inside the `mod _` block that declares its data type, where the block's variables are the first of the type's
/// So too where a parameter of its data type is not yet known.
/// So too where an `open` line above the block brings the parameter's spelling. A group in the block then counts as one that binds a spelling which
/// spelled like is kept. One that repeats is told apart by primes, in a clause and in a case alike, and the primed name is held to the same.
/// spelling of an own item that the endpoint shows. A variable that is spelled like the library keeps its name, and so is told from an
/// such a name itself: `*` would be read as the part of `◌*◌`. The field is then printed in operator form.
/// text fixes its type, so a λ in it types its binder. Each printed type is then read again, and is the type that
/// that binder inward the word means the variable, and in a pattern of another clause it is read as the constructor (it
/// that the first explicit argument whose declared type MENTIONS the implicit be a variable. In each, that type drops the
/// that was printed. The operators are data types, so two types are equal only if they are the same tree. Each tree of one layer or
/// The built-in `×` is printed as the operator that it is read as, `infixr 2`, and the text is read back as the type that was printed. The
/// the case's variable would tell, `keep`'s implicit argument, stays written.
/// The core text format writes an implicit argument like any other: what `antt-text`'s own parser reads has not moved.
/// The declared types are followed through a path that is applied to a dimension: `p i` is of the record that `p` is a path in
/// the definition is called: a leading implicit binder and one that follows an explicit binder, of a definition, of a field's
/// The first goal of `name`: its context, and its type as stated (without the normal form after it).
/// The heads of these tests are sealed constants, whose declared type stands under the seal; `Both`'s `B` is left out only if the
/// The metavariable still stands in the print, in the implicit argument that gives the constructor its type. The
/// the operator that is infix to the right; a closed one; and two of three places, one with places at both ends, which have one
/// the other, each tells its own record. Each printed type is then put back, and is admitted.
/// The positions are those of the head's whole telescope: inside the head's own `mod _` block, where the block's parameters are not
/// the record that the λ's variable is of (the goal is not `P (h (λ C X. C.id X))`, which antt does not read). The goal pasted back as its
/// the result, is none of the telescope's.
/// The rule, case by case. Each printed type is then put back as the body of a declaration, and is admitted.
/// The same for a record value's first and last field, and for a list of levels. Unspaced, `record {-f = x-; g- = x-}` reads back as one
/// The same for what antt TELLS THE USER TO WRITE: the edit that decides an implicit argument or a constructor's field which was left
/// The same where the blocks are less plain. A top-level operator of the parameter's spelling is hidden in the block. An unnamed parameter, an implicit
/// the two variables had two names, the message read "as printed, the two types are identical: expected type `G1 x`,
/// the type that was printed.
/// the type that was printed.
/// the variable whose type it is.
/// them. Each printed type is then read again, and is the type that was printed: what is of the one is of the other.
/// told by the definition's declared type. So too where it is a binder whose type is a shorthand for the record's. Guards against printing `(idF 𝒞).map X Y f`, which is read with `X` at the first
/// trees are equal only if they are the same tree: each is written prefix, printed as a goal, and then held against its printed text by
/// two (an operator of three places has one place filled at a time) stands as a domain, as a codomain, as both, and in a function
/// Two names that are the display's own though they do not look it, and a message that compares two TEXTS. A λ does not
/// Two operators that share a name part are read together (spec §2.4, restriction R2). So an operator stays prefix where a function of
/// two types by the other, whichever way round, before `k2 C` settles both. And where the metavariable stands at a dimension, so that its solution begins with a λ over the
/// type is then read again in the block, and is the type that was printed.
/// type that is itself a domain or an operand, where the function type keeps its parentheses. Some two thousand goals, which take
/// type, which the type that is expected of it gives. Each printed type is then read again, and is the type that was printed.
/// types of the positions before the one that determines it are found there.
/// undetermined (the report's `"edit"`, and "to decide it, write: …"), and the binding that a clause lacks. Each is taken as it is
/// unfolds, an unsolved metavariable's type, and a comparison that had to wait and is refused at the declaration's end, as a goal and
/// was brought, by which mark an opened FIELD is written as the projection; the parameter is written by its own name whatever that mark says.
/// was once a fault). The proposal is added with its `?` filled, and all is admitted. (How the question is recorded and replayed:
/// was printed.
/// What a case of an `elim` binds counts as typed only where the text fixes the motive and the type of the scrutinee.
/// Whatever parentheses the printer leaves out, the text is read back as the tree that was printed. The operators are constructors, so two
/// Where a λ's binder counts as typed: where the λ stands in a place whose type the text fixes. The sign is `keep`'s
/// with one argument too many.) So it is for a data type in a `mod _` block, whose parameters are the kernel's data type's too.
/// written in full the refusal read "first differ where one has `(pd (pd …` (expected), right after `Big2`, and the other has
/// written; beside level arguments; and in an application that goes on past the telescope.
];
a ∈ s = (s a).0
a-face : Path Rc (record {{ g = λ a. a }}) (record {{ g = λ a. a }})
a-face = λ i. ?
a-face-filled-in : (n : ℕ) → Is n
a-face-filled-in n = let p : Path With (record {{ fst = record {{ g = λ a. a }} ; snd = _ }}) (record {{ fst = record {{ g = λ a. a }} ; snd = n }}) = λ i. ? in the (Is (p 0).snd) (is n)
a-function-by-a-name : (h : Fam ((C : Cat) → (X : C.Ob) → C.Hom X X)) → P (h (λ C X. C.id))
a-function-by-a-name h = ?
a-functions-result : (g : ℕ → Cat) (n : ℕ) (x : (g n).Ob) (k : (g n).Hom x x → ℕ) → P (k (g n).id)
a-functions-result g n x k = ?
a-path : (K : Cat) (p : (i : 𝕀) → Cat [ i = 0 ↦ K | i = 1 ↦ K ]) (i : 𝕀) (x : (p i).Ob) (k : (p i).Hom x x → ℕ) → P (k (p i).id)
a-path K p i x k = ?
a-path-by-a-name : (K : Cat) (p : Line Cat K K) (i : 𝕀) (x : (p i).Ob) (k : (p i).Hom x x → ℕ) → P (k (p i).id)
a-path-by-a-name K p i x k = ?
a-record-literal : (h : Cat → ℕ) → P (h record {{Ob = ℕ; Hom = λ _ _. ℕ; id = zero; comp = λ f g. f}})
a-record-literal h = ?
a-subtype : (K : Cat) (i : 𝕀) (c : Cat [ i = 0 ↦ K ]) (x : c.Ob) (k : c.Hom x x → ℕ) → P (k c.id)
a-subtype K i c x k = ?
a-tuple : (t : ℕ × Cat) (x : t.1.Ob) (k : t.1.Hom x x → ℕ) → P (k t.1.id)
a-tuple t x k = ?
a1 : (lib : Tg (suc zero)) → ℕ
a1 lib = let e : g1 lib' ≡ zero = ? in let u : G2 zero (g1 lib) = rw e ? in zero
abbrev Ap : (ℕ → Type 0) → ℕ → Type 0
abbrev Arrow : Type 0
abbrev back0 : (x- : ℕ) → Type 0
abbrev back0 : Type 0
abbrev back1 : (x- : ℕ) → Type 0
abbrev back1 {{ -ℓ }} : Type -ℓ
abbrev back2 : (x! : ℕ) → Type 0
abbrev back2 {{ ℓ- }} : Type ℓ-
abbrev Between : {a b : ℕ} → Line a b → Line a b → Type 0
abbrev ByCases {ℓ} : ℕ → Type (ℓ + 1)
abbrev const : {{A B : Type 0}} → A → B → A
abbrev Contr : (C : Type 0) → Type 0
abbrev Drops {ℓ} : Type 0 → Type 0
abbrev El : ℕ → Type 0
abbrev Eqv : (A B : Type 0) → Type 0
abbrev F : ℕ → Type 0
abbrev Fam : Type 1 → Type 1
abbrev Fam : {{A : Type 0}} → Mag A → Type 0
abbrev Fam : ℕ → Type 0
abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0
abbrev Fn : Type 0
abbrev Foo : ℕ → Type 0
abbrev half : ℕ → ℕ
abbrev hidden : ℕ → N₁
abbrev hProp {ℓ} : Type (ℓ + 1)
abbrev Joined {κ ℓ} : Type ((κ ⊔ ℓ) + 1)
abbrev K : Type 0 → Type 0
abbrev Keep {κ ℓ} : Type (κ + 1)
abbrev kept : N₁
abbrev Kitten : Type 1
abbrev Kitty : Type 1
abbrev Kitty : Type 1
abbrev Kitty : Type 1
abbrev KN : ℕ → Type 0
abbrev Line : (A : Type 1) → A → A → Type 1
abbrev Line : ℕ → ℕ → Type 0
abbrev Line : ℕ → ℕ → Type 0
abbrev Line : ℕ → ℕ → Type 0
abbrev Line : ℕ → ℕ → Type 0
abbrev Line : ℕ → ℕ → Type 0
abbrev Lines : ℕ → Type 0
abbrev Ln {ℓ} : {A : Type ℓ} → A → A → Type ℓ
abbrev Ln {ℓ} : {A : Type ℓ} → A → A → Type ℓ
abbrev Overℕ : (ℕ → ℕ → Type 0) → Type 0
abbrev Overℕ' : (ℕ → ℕ → Type 0) → Type 0
abbrev P : ℕ → {u : Unit {0}} → Type 0
abbrev Path : (A : Type 0) → A → A → Type 0
abbrev Pick : (a b : ℕ) → Ways a b → Type 0
abbrev Pick {ℓ} : ℕ → Type (ℓ + 1)
abbrev plus : ℕ → ℕ → ℕ
abbrev Pth : (A : Type 0) → A → A → Type 0
abbrev pub ◌≡◌ : {A : Type 0} → A → A → Type 0
abbrev Q : (c : Cat) → c.Ob → Type 0
abbrev rfl : {{ {a} : ℕ }} → Path ℕ {a} {a}
abbrev Set {κ ℓ} : Type κ → Type (κ ⊔ (ℓ + 1))
abbrev Short : Cat → Type 0
abbrev Square : ℕ → Type 0
abbrev t : (𝒞 : Cat) (X Y : 𝒞.Ob) (f : 𝒞.Hom X Y) → Same ((idF 𝒞).map f) f → ℕ
abbrev Twice : (C : Cat) (A : C.Ob) → C.Hom A A → Type 0
abbrev Twin : Type 1
abbrev u : (𝒞 : Cat) (F : Short 𝒞) (X Y : 𝒞.Ob) (f : 𝒞.Hom X Y) → Same (F.map f) f → ℕ
abbrev {name} : {ty}
abbrev ◌∈◌ {κ ℓ} : {α : Type κ} → α → Set {κ, ℓ} α → Type ℓ
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
abbrev ◌≡◌ : {{A : Type 0}} → A → A → Type 0
abbrev ◌≡◌ : {{A : Type 0}} → A → A → Type 0
absent : List ℕ
absent = empty {{ -B = ℕ}}
Along : {A : Type 0} → (𝕀 → A) → Type 0
along : {g : Unit {0} → Type 0} → Q g → L (λ i. g)
Along f = ℕ
along y = zero
Any : {A : Type 0} → (A → Type 0) → A → Type 0
Any : {{A : Type 0}} → (A → Type 0) → List A → Type 0
Any F x = ℕ
Any P l = ℕ
AnyFirst : {A : Type 0} → A → (A → Type 0) → Type 0
AnyFirst x F = ℕ
Ap G n = G n
App : {{A : Type 0}} (F : A → Type 0) (a : A) → F a → ((x : A) → F x) → Type 0
App F a x y = ℕ
apply : {{B : Type 1}} → (B → ℕ) → ℕ
apply f = zero
apply2 : {{B D : Type 1}} → (B → D → ℕ) → ℕ
apply2 f = zero
Arrow = ℕ → ℕ
At : (P : ℕ → Type 0) {a : ℕ} (x : P a) → Type 0
at : (P : ℕ → Type 0) {a : ℕ} (x : P a) → ℕ
at : {g : Unit {0} → Type 0} → Q g → (F : (Unit {0} → Type 0) → Type 0) → F g → F g
at P x = zero
At P x = ℕ
at y F x = x
at-parameters : (H : ℕ → ℕ → Type 0) (h : ((o : Over ℕ H) → H zero zero) → ℕ) → P (h (λ o. o.unit))
at-parameters H h = ?
back0 = {}
back0 x- = {}
back1 = {}
back1 x- = {}
back2 = {}
back2 x! = {}
bad : (k : ℕ) → At (λ _. ℕ) {{a = zero}} k → At (λ _. ℕ) {{a = suc zero}} k
bad k u = u
Beside : Type 1 → Type 1 → Type 1
Beside a b = a
Between {a = a} {b = b} p q = (i : 𝕀) → Line a b [ i = 0 ↦ p | i = 1 ↦ q ]
Big2 pad x pad2 = ℕ
Both : {A B : Type 0} → A → (ℕ → B) → Type 0
both a b = a
Both a f = ℕ
by-clauses : {{ -A : Type 0}} → List -A → ℕ
by-clauses {{ -B = T}} (cons x xs) = zero
by-clauses {{ -B = T}} [] = zero
ByCases n = Pick {ℓ} n
component : (c : Cat × ℕ) (x : c.0.Ob) → P (c.0.id {{X = x}}) → ℕ
component c x h = h
computed : (f : ℕ → Cat) (x : (f zero).Ob) → Q (f zero) x → ℕ
computed f x h = h
const : (a : ℕ) → Line a a
const a = λ i. a
const a b = a
const BROUGHT_AND_BOUND_ANEW: [(&str, &str, &str); 3] = [
const PRE: &str = "\
Contr C = (c : C) × ((x : C) → Pth C x c)
Crossed x y = ℕ
Crossed {κ ℓ} : Keep {κ, ℓ} → Keep {ℓ, κ} → Type 0
dash n a = n
data Along {ℓ} (x : Ring {ℓ}) : Type 0 where
data Around (x : Circle) : Type 0 where
data At' {ℓ} {A : Type ℓ} {f : A → A} (x : Glued A f) : Type 0 where
data Box : Type 1 where
data Boxed {ℓ} (A : Type ℓ) : Type ℓ where
data Bx (A : Type 1) : Type 1 where
data Bx : Type 0 where
data Bx : Type 0 where
data Circle : Type 0 where
data D : {u : Unit {0}} → Type 0 where
data Dc (A : Type 0) : Type 0 where
data Dd : Type 0 where
data E : Type 0 where
data Fam : Type 0 where
data Fin : ℕ → Type 0 where
data Glued {{ℓ}} (A : Type ℓ) (f : A → A) : Type ℓ where
data Glued {ℓ} (A : Type ℓ) (f : A → A) : Type ℓ where
data Good {ℓ} (F : Type ℓ → Type ℓ) : Type 0 where
data H : Type 1 where
data Hold (a b : ℕ) : Type 0 where
data Holds {ℓ} (X : Type ℓ) : Type ℓ where
data Holds {ℓ} (X : Type ℓ) : Type ℓ where
data Hp : Type 0 where
data if◌then◌else◌ (A B C : Type 0) : Type 0 where
data if◌then◌else◌ (A B C : Type 0) : Type 0 where
data Is : ℕ → Type 0 where
data Ix : Tw → Type 0 where
data Lift {ℓ} : Type ℓ where
data List (A : Type 0) : Type 0 where
data Lv : Type 0 where
data N₁ : Type 0 where
data N₂ : Type 0 where
data On (n : ℕ) : Type 0 where
data On (n : ℕ) : Type 0 where
data On (n : ℕ) : Type 0 where
data OnFamily {a : ℕ} (p : (i : 𝕀) → (ℕ → ℕ) [ i = 0 ↦ λ x. a | i = 1 ↦ λ x. a ]) : Type 0 where
data OnLine {a b : ℕ} (p : Line a b) : Type 0 where
data OnLines {a : ℕ} (f : ℕ → Line a a) : Type 0 where
data OnSquare {a : ℕ} (s : Square a) : Type 0 where
data Other : Type 0 where
data P (n : ℕ) : Type 0 where
data P (n : ℕ) : Type 0 where
data P : E → Type 0 where
data P : ℕ → Type 0 where
data P {{A : Type 0}} (a : A) : Type 0 where
data Pr : Type 0 where
data Pt2 (A : Type 0) (a : A) : Type 0 where
data Q (g : Unit {0} → Type 0) : Type 0 where
data Q : Type 0 → Type 1 where
data Q : Type 0 → Type 1 where
data Q₁ (n : N₁) : Type 0 where
data R (x : X) : Type 0 where
data Ring : Type 0 where
data Ring {{ℓ}} : Type ℓ where
data Ring {ℓ} : Type ℓ where
data S : Type 1 where
data Sig (A : Type 0) (B : A → Type 0) : Type 0 where
data Sign : Type 0 where
data Steps : ℕ → Type 0 where
data Tag (n : ℕ) : Type 0 where
data Tg (n : ℕ) : Type 0 where
data Tg (n : ℕ) : Type 0 where
data Tg (n : ℕ) : Type 0 where
data Tg (n : ℕ) : Type 0 where
data Tg (n : ℕ) : Type 0 where
data Tg (n : ℕ) : Type 0 where
data Tg (n : ℕ) : Type 0 where
data Tg (n : ℕ) : Type 0 where
data TR (R : Pt) : Type 0 where
data TRm (r : R-) : Type 0 where
data Tw : Type 0 where
data Two : Type 0 where
data Up { -ℓ } (A : Type 0) : Type -ℓ where
data Vec : Type 0 where
data Vec : ℕ → Type 0 where
data Vq (A : Type 0) : ℕ → Type 0 where
data W (n : ℕ) (y : Tg n) : Type 0 where
data W (n : ℕ) (y : Tg n) : Type 0 where
data Ways (a b : ℕ) : Type 0 where
data Ways (a b : ℕ) : Type 0 where
data Wr : Type 0 where
data Ww : Type 0 where
data X : Type 0 where
data X : Type 0 where
data ¬◌ (A : Type 0) : Type 0 where
data ¬◌ (A : Type 0) : Type 0 where
data ℕ : Type 0 where
data ∼◌ (A : Type 0) : Type 0 where
data ◌† (A : Type 0) : Type 0 where
data ◌† (A : Type 0) : Type 0 where
data ◌‡ (A : Type 0) : Type 0 where
data ◌≈◌ (A B : Type 0) : Type 0 where
data ◌≈◌ (A B : Type 0) : Type 0 where
data ◌⊎◌ (A B : Type 0) : Type 0 where
data ◌⊎◌ (A B : Type 0) : Type 0 where
data ◌⊗◌ (A B : Type 0) : Type 0 where
data ◌⊘◌ (A B : Type 0) : Type 0 where
data ◌⊞◌ (A B : Type 0) : Type 0 where
data ◌⊞◌ (A B : Type 0) : Type 0 where
data ◌⟨◌⟩◌ (A B C : Type 0) : Type 0 where
data ◌⟨◌⟩◌ (A B C : Type 0) : Type 0 where
data ⟦◌⟧ (A : Type 0) : Type 0 where
data ⟦◌⟧ (A : Type 0) : Type 0 where
Dim : (a b : ℕ) → (𝕀 → Line a b → Type 0) → Type 0
Dim a b F = ℕ
Down {A = A} u = A
Down {ℓ κ} : {A : Type ℓ} → ULift {ℓ, κ} A → Type ℓ
Drops A = A
e : (t0 : Tg zero) → ℕ
e t0 = let a : Big2 {} t0 {} = ? in let c : Big2 {} t0 {} = a in zero
e5 : (x : Tg zero) → ℕ
e5 x = let e : h1 x ≡ zero = ? in let u : G2 zero (f2 h1 x) = rw e ? in zero
e6 : (x : Tg zero) → ℕ
e6 x = let e : h1 x ≡ zero = ? in let u : G2 zero (f3 h1 x) = rw e ? in zero
each : (x : ℕ) → Tg x
Each : {{n m : ℕ}} → Sig (El m) (λ _. Tag n) → Sig (El n) (λ _. Tag m) → Type 0
each x = tg
Each x y = ℕ
either : {A : Type 0} → A → List A → A → A
either a l b = a
El (suc n) = ℕ
El zero = ℕ × ℕ
empty : {{ -A : Type 0}} → List -A
empty = []
ends : (K : Cat) (p : Path Cat K K) (i : 𝕀) (x : (p i).Ob) → P ((p i).id {{X = x}}) → ℕ
ends K p i x h = h
Eq {A = A} x y = A
Eq {ℓ} : {A : Type ℓ} → A → A → Type ℓ
Eqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))
F = elim [ zero ↦ ℕ | suc m ↦ ℕ ]
f {ℓ} : (φ : 𝔽) → (ℕ → [ φ ] → Type ℓ) → Type (ℓ + 1)
f φ u = Type ℓ
f2 g x = zero
f3 g x = zero
f9 : (m : ℕ) → P m → Tg m
f9 m (mk _ p) = let t : Tg m = _ in let a : W m t = p in let e : g1 t ≡ zero = ? in let u : (hl : Tg (suc m)) → G2 zero (g1 hl) = rw e ? in tg
Fam (suc m) = ℕ → ℕ
Fam A P = (a : A) → P a
Fam T = T → ℕ
Fam zero = ℕ
Fam {{A = A}} M = (* : A) → Same * (M.mul M.one M.one)
Fam {ℓ κ} : (A : Type ℓ) → (A → Type κ) → Type (ℓ ⊔ κ)
Fams : (a b : ℕ) → Fam a b → Type 0
Fams a b F = ℕ
Fib A B f b = (a : A) × Pth B (f a) b
flip : {M : Type 0} → Mag M → Mag M
flip m = record { mul = λ a b. m.mul b a; one = m.one }
Fn = ℕ → ℕ
fn a_blocks_parameter_is_found_among_the_variables_of_all_the_blocks_around() {
fn a_blocks_parameter_of_a_spelling_that_an_open_line_brings_is_in_operator_form_too() {
fn a_blocks_parameter_that_is_an_operator_is_printed_in_operator_form() {
fn a_brace_is_kept_from_a_label_or_a_level_that_begins_or_ends_with_a_dash() {
fn a_brace_is_kept_from_a_name_that_begins_or_ends_with_a_dash() {
fn a_brace_is_kept_from_such_a_name_in_a_clause_that_antt_proposes() {
fn a_brace_is_kept_from_such_a_name_in_more_pieces_of_advice() {
fn a_brace_is_kept_from_such_a_name_in_the_advice_of_a_refusal() {
fn a_brace_is_kept_from_such_a_name_in_what_antt_tells_the_user_to_write() {
fn a_call_that_stops_before_an_implicit_argument_is_written_under_a_lambda() {
fn a_case_types_its_binders_only_where_the_text_fixes_the_motive_and_the_scrutinees_type() {
fn a_constructor_of_a_type_without_parameters_levels_or_indices_tells_its_type() {
fn a_constructor_whose_spelling_is_shared_is_printed_by_its_own_name() {
fn a_definition_that_is_not_marked_abbrev_is_a_sealed_constant() {
fn a_derived_definition_is_printed_with_its_types_implicit_parameters_as_implicit() {
fn a_field_of_an_opened_value_is_printed_by_the_name_that_the_open_line_gave_it() {
fn a_fields_implicit_arguments_are_printed_alike_all_over_a_report() {
fn a_fields_implicit_arguments_are_printed_as_implicit_ones() {
fn a_function_of_dimensions_tells_what_its_body_tells() {
fn a_hint_that_is_a_part_of_an_opened_operator_is_primed() {
fn a_kept_value_and_a_faces_value_are_read_by_their_types() {
fn a_lambda_that_is_an_argument_of_a_variable_of_the_context_tells_its_variables_records() {
fn a_lambda_that_stands_where_the_text_fixes_its_type_types_its_binder() {
fn a_lambdas_variable_and_a_primed_variable_tell_nothing() {
fn a_level_is_told_through_a_definition_that_unfolds_everywhere() {
fn a_long_chain_of_fields_still_tells_its_record() {
fn a_mention_in_braces_is_kept_from_a_dash() {
fn a_normal_form_that_differs_only_in_what_is_left_out_is_not_said() {
fn a_path_applied_to_a_dimension_is_printed_as_one_writes_it() {
fn a_path_constructor_is_printed_as_one_writes_it() {
fn a_path_constructor_is_printed_as_one_writes_it_in_the_block_that_declares_it() {
fn a_path_constructor_is_printed_as_one_writes_it_where_a_parameter_is_a_metavariable() {
fn a_path_constructors_implicit_field_is_printed_as_an_implicit_one() {
fn a_printed_cases_binder_is_not_named_like_a_constructor_that_the_declaration_binds_anew() {
fn a_product_is_read_back_as_the_same_type() {
fn a_proposed_pattern_names_no_variable_like_a_constructor() {
fn a_proposed_pattern_names_no_variable_like_a_constructor_that_the_declaration_binds_anew() {
fn a_refusal_writes_the_braces_of_a_field_that_a_variables_type_tells() {
fn a_reports_line_prints_a_fields_implicit_arguments_as_implicit_ones() {
fn a_signature_is_printed_with_its_braces() {
fn a_subtype_whose_cofibration_holds_outright_is_printed_as_one_writes_it() {
fn a_term_that_failed_its_check_is_printed_with_every_implicit_argument() {
fn a_variable_that_stands_only_in_what_is_not_written_needs_no_name() {
fn a_variable_that_the_reader_cannot_write_tells_nothing() {
fn a_variable_whose_type_was_a_metavariable_when_it_was_bound_tells_its_record() {
fn an_abstraction_over_dimensions_is_printed_as_one_writes_it() {
fn an_application_of_an_operator_is_printed_in_operator_form() {
fn an_implicit_argument_is_left_out_where_a_printed_argument_determines_it() {
fn an_operator_stays_prefix_beside_one_that_shares_a_part_with_it() {
fn an_operators_application_before_an_arrow_is_read_back_as_the_same_type() {
fn antt_type_writes_the_implicit_arguments_of_a_field_of_a_call_in_braces() {
fn goal(c: &Checked, name: &str) -> (String, String) {
fn in_a_goals_record_a_variable_that_the_record_lists_tells_its_type() {
fn level_arguments_are_left_out_where_the_arguments_determine_them() {
fn no_level_is_told_from_under_a_face() {
fn the_core_format_prints_an_implicit_argument_like_any_other() {
fn the_cubical_terms_are_printed_as_one_writes_them() {
fn the_cubical_types_are_printed_as_one_writes_them() {
fn the_declared_types_are_followed_through_a_path_that_is_applied() {
fn the_positions_are_counted_alike_inside_a_block_beside_levels_and_past_the_telescope() {
fn two_terms_seen_side_by_side_never_read_alike() {
fn vproj_and_the_equivalence_of_a_v_type_are_printed_as_one_writes_them() {
fn what_is_printed_with_fewer_parentheses_is_read_back_as_the_same_tree() {
fn what_no_printed_argument_determines_exactly_is_written() {
fn where_one_side_of_a_refusal_is_cut_both_write_every_implicit_argument() {
fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
Fold : {{A : Type 0}} {{B : Type 1}} → (A → B → B) → B → List A → Type 0
Fold f z l = ℕ
Foo n = ℕ
g : (a : ℕ) (i : 𝕀) → ℕ
g : (a b : ℕ) (i : 𝕀) → Held a b (hold (λ v. elim v as (λ x. ℕ) [ w0 ↦ a | w1 p ↦ keep (p i) ]))
g a b i = ?
g a i = lem (glue a i) {filling}
g0 : (m n : ℕ) → Same (m + n) m
g0 : (x- : ℕ) → TRm (record {{ -f = x-; g- = x- }})
g0 : nm {{ -n = zero }} tg → ℕ
g0 : Q₁ low
g0 = ?
g0 m n = ?
g0 u = ?
g0 x- = ?
g1 : (m n : ℕ) → Same (◌+◌ m n) m
g1 : (x- : ℕ) → At (λ _. ℕ) {{a = x- }} x- → ℕ
G1 : {{n : ℕ}} (y : Tg n) → Type 0
G1 : {{n : ℕ}} (y : Tg n) → Type 0
g1 : {{n : ℕ}} (y : Tg n) → ℕ
g1 m n = ?
g1 n = ?
g1 x- u = ?
g1 y = zero
g1 y = zero
G1 y = ℕ
G1 y = ℕ
g1 {{ -ℓ }} : ℕ → Up {{ -ℓ }} ℕ
G2 : (k m : ℕ) → Type 0
g2 : (x! : ℕ) → np {{ !n = x! }} tg → ℕ
g2 : (◌⊓◌ : ℕ → ℕ → ℕ) (m : ℕ) → Same (◌⊓◌ m m) m
G2 k m = ℕ
G2 k m = ℕ
g2 n = ?
g2 x! u = ?
g2 {{ ℓ- }} : ℕ → Up {{ ℓ- }} ℕ
g2 ◌⊓◌ m = ?
gl : (i : 𝕀) → ℕ
gl i = lemL (loop i) ?
goal : (h : ((C : Cat) → (X : C.Ob) → C.Hom X X) → ℕ) → P (h (λ C X. C.id))
goal : ℕ
goal = apply (λ C. k2 C (λ A f. takes2 (C.comp f f) ?))
goal h = ?
H : {A : Type 0} (x : K A) (y : List A) → Type 0
H : {T : Type 1} → T → Type 0
H x = ℕ
H x y = ℕ
h1 y = zero
H10 : {n : ℕ} (x : Vec (plus n n)) (f : Fam n) (y : Vec n) → Type 0
H10 x f y = ℕ
H12 : {a : ℕ} (x : Ap (λ _. ℕ) a) (y : Tg a) → Type 0
H12 x y = ℕ
H13 : {a b : ℕ} (x : Ap (λ _. ℕ) b) (y : Tg a) (z : Tg b) → Type 0
H13 x y z = ℕ
H2 : {n : ℕ} (x : F n) (y : Tg n) → Type 0
H2 x y = ℕ
H3 : {R : Pt} (x : R.car) (y : TR R) → Type 0
H3 x y = ℕ
H5 : {n : ℕ} (x : Vec (half n)) (y : Tg n) → Type 0
H5 x y = ℕ
H7 : {A : Type 0} (x : K A) (f : A) (y : List A) → Type 0
H7 x f y = ℕ
H8 : {a : ℕ} (p : (i : 𝕀) → ℕ [ i = 0 ↦ half a ]) (y : Tg a) → Type 0
H8 p y = ℕ
half (suc (suc n)) = suc (half n)
half (suc zero) = zero
half zero = zero
Has x = ℕ
Has {ℓ} : {A : Type ℓ} → A → Type 0
Hb : Bx (ℕ → Type 0) → Type 1
Hb b = Type 0
Held : (a b : ℕ) → Hold a b → Type 0
Held a b h = ℕ
Here {A = A} x = A
Here {A = A} x = A
Here {ℓ} : {A : Type ℓ} → A → Type ℓ
Here {ℓ} : {A : Type ℓ} → A → Type ℓ
hh : ℕ
hh = zero
hidden : (w : ℕ) (i : 𝕀) → Hb (bx (λ x. Kw {{A = Foo x}} w (λ p. On (keep (p i)))))
hidden = λ low. kept
hidden w i = ?
holed : (k : ℕ) → Same k k → At (λ _. ℕ) {{a = zero}} k → At (λ _. ℕ) {{a = suc zero}} k
holed k s u = ?
hProp = (P : Type ℓ) × (P → P)
i2 : ℕ
i2 = let e : S hh hh ≡ zero = ? in let u : (hh : Tg zero) → G2 zero (S hh hh) = rw e ? in zero
idF : (𝒞 : Cat) → Fun 𝒞
idf : {X : Type 0} → X → X
idf x = x
idF 𝒞 = record { map = λ f. f }
idl x = x
idl {{ℓ}} : {{A : Type ℓ}} → A → A
if a then b else c = b
if ff then a else b = b
if tt then a else b = a
if◌then◌else◌ : ℕ → ℕ → ℕ → ℕ
if◌then◌else◌ {ℓ} : {A : Type ℓ} → Two → A → A → A
InByCases n x = ℕ
InByCases {ℓ} : (n : ℕ) → ByCases {ℓ} n → Type 0
InDrops x = ℕ
InDrops {ℓ} : Drops {ℓ} ℕ → Type 0
infix 0 if◌then◌else◌
infix 1 if◌then◌else◌
infix 1 if◌then◌else◌
infix 1 if◌then◌else◌
infix 1 ∼◌
infix 1 ◌‡
infix 2 ◌‡
infix 3 if◌then◌else◌
infix 3 ¬◌
infix 3 ¬◌
infix 3 ¬◌
infix 30 ◌≤◌
infix 4 ◌≈◌
infix 4 ◌≈◌
infix 4 ◌≈◌
infix 4 ◌≈◌
infix 4 ◌≈◌
infix 4 ◌≡◌
infix 4 ◌≡◌
infix 4 ◌≡◌
infix 4 ◌≡◌
infix 4 ◌≡◌
infix 4 ◌▸◌
infix 4 ◌◂◌
infix 50 ◌∈◌
infix 8 ¬◌
infix 8 √◌
infix 9 ◌†
infix 9 ◌†
infix 9 ◌†
infixl 2 ◌⊘◌
infixl 5 ◌⟨◌⟩◌
infixl 5 ◌⟨◌⟩◌
infixl 6 ◌+◌
infixl 6 ◌+◌
infixl 6 ◌+◌
infixl 6 ◌∘◌
infixl 6 ◌∸◌
infixl 6 ◌⊕◌
infixl 6 ◌⊞◌
infixl 6 ◌⊞◌
infixl 6 ◌⟨◌⟩◌
infixl 7 ◌*◌
infixl 7 ◌+◌
infixl 8 ◌⊞◌
infixr 1 ◌⊎◌
infixr 1 ◌⊎◌
infixr 2 ◌⊗◌
infixr 5 ∇◌
infixr 5 ◌§
infixr 5 ◌∷◌
infixr 5 ◌∷◌
InJoined x = ℕ
InJoined {κ ℓ} : Joined {κ, ℓ} → Type 0
InKeep x = ℕ
InKeep {κ ℓ} : Keep {κ, ℓ} → Type 0
InOne x = ℕ
InOne {κ} : Keep {κ, κ} → Type 0
InShut x = ℕ
InShut {ℓ} : Shut {ℓ} → Type 0
inside f a b = f b
Is : (B : Type 0) → B → Type 0
Is B b = ℕ
Joined = hProp {κ ⊔ ℓ}
k : {u : Unit {0}} → Type 0
k : {{ {n} : ℕ }} → ((x : ℕ) → Tg {n}) → ℕ
k = ℕ
K A = ℕ
k f = zero
K f = ℕ
k n a = n
k2 : (C : Cat) → ((A : C.Ob) → C.Hom A A → ℕ) → ℕ
K2 : {A : Type 0} {z : A} (xs : List A) (p : Pt2 A z) → Type 0
k2 C g = zero
K2 xs p = ℕ
keep : {A : Type 0} → A → A
keep : {{A : Type 0}} → A → A
keep : {{A : Type 0}} → A → A
Keep = Type κ
keep x = x
keep x = x
keep x = x
keep x = zero
keep {{ℓ}} : {{A : Type ℓ}} {{f : A → A}} → Glued A f → ℕ
keepL x = zero
keepL {{ℓ}} : Ring {{ℓ}} → ℕ
kept : ℕ → ℕ
kept = low
kept n = let z : Rc = record {{ g = λ a. a }} in ?
kept-and-filled-in : (n : ℕ) → Is n
kept-and-filled-in n = let z : With = record {{ fst = record {{ g = λ a. a }} ; snd = _ }} in let w : ℕ = ? in the (Is z.snd) (is n)
Kitten = Kitty
Kitty = Cat
Kitty = Cat
Kitty = Cat
KN n = ℕ
Kw : {{A : Type 0}} → A → (Line zero zero → Type 0) → Type 0
Kw w f = ℕ
L : {T : Type 1} → ((i : 𝕀) → T) → Type 0
L x = ℕ
l1 : ℕ
l1 = let e : ◌≡◌ {A = ℕ → ℕ} (λ x. S x x) (λ x. zero) = ? in let u : K (λ x. S x x) = rw e ? in zero
late : (C : Cat) (A : C.Ob) (f : C.Hom A A) (u : Same (C.comp f f) f) (v : (x : C.Hom A A) → ℕ) → Type 0
late C A f u v = App _ (C.comp f f) u v
lead n a b = n
lem : {g : Unit {0} → Type 0} → Q g → H g
lem x p = zero
lem y = zero
lem {{ℓ}} : {{A : Type ℓ}} {{f : A → A}} (x : Glued A f) → Pk (keep x) → ℕ
lemL x p = zero
lemL {{ℓ}} : (x : Ring {{ℓ}}) → Pk (keepL x) → ℕ
len : {{ {a} : Type 0 }} → List {a} → ℕ
len xs = zero
levels A x u v = ?
levels {{ℓ}} : (A : Type ℓ) (x : A) → Same (idl zero) zero → Wrapl (idl x) → ℕ
lib' = tg
Line A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
Line a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]
Line a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]
Line a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]
Line a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]
Line a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]
Lines a = (i : 𝕀) → Line a a [ ]
Ln {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
Ln {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
m + n = m
m + n = m
m : (a b : ℕ) (v : Ways a b) (i : 𝕀) → Held a b (hold (λ z. elim v as (λ x. Pick a b z) [ w0 ↦ a | w1 p ↦ keep (p i) ]))
m a b v i = ?
m ≤ n = ℕ
matched : Q₁ (elim N₁.low as (λ x. N₁) [ low ↦ low ])
matched = q₁
mod _ (_ : ℕ) {{A : Type 0}} (i : 𝕀) (◌≤◌ : A → A → Type 0) where
mod _ (A : Type 0) (P : A → Type 0) where
mod _ (A : Type 0) (◌≤◌ : A → A → Type 0) (◌⊔◌ : A → A → A) (⌊◌⌋ : A → A) (◌⊗◌ : A → A → A) (◌≤'◌ ◌≤''◌ : A → A → Type 0) where
mod _ (A : Type 0) where
mod _ (B : Type 0) where
mod _ (k : ℕ) where
mod _ (M : Mag ℕ) where
mod _ (M : Type 0) (𝓜 : Mag M) (𝓣 : Two M) where
mod _ (Ob : Type 0) where
mod _ (𝓞 : Ord) where
mod _ {n : ℕ} (a : P n) where
mod _ {n : ℕ} (x : KN n) where
mod _ {X : Type 0} (x₀ : X) where
n2 (mk _ p) (mk _ q) = let t : Tg zero = _ in let a : W zero t = p in let s : Tg (suc zero) = _ in let b : W (suc zero) s = q in let u : G1 t = ? in let v : G1 s = u in zero
n2 : P zero → P (suc zero) → ℕ
nat : Mag ℕ
nat = record { mul = λ a b. a; one = zero }
nm : { -n : ℕ} (y : Tg -n) → Type 0
nm y = ℕ
no-update : (g : Par ℕ → ℕ) (h : (Par (ℕ → ℕ) → ℕ) → ℕ) → P (h (λ y. g (record {{ a = y.a; b = y.b; c = zero }}))) → ℕ
no-update g h e = e
none : {A : Type 0} → List A
none = []
none n a = n
np : { !n : ℕ} (y : Tg !n) → Type 0
np y = ℕ
Of : {{n : ℕ}} → El n → Tag n → Type 0
Of x t = ℕ
Of {A = A} b = A
Of {ℓ} : {A : Type ℓ} → Boxed A → Type ℓ
on : {{A : Type 0}} → A → Arrow
on x = λ n. n
OnFun : (𝕀 → ℕ) → Type 0
OnFun f = ℕ
open nat use one as 𝟘
outside : (a b : ℕ) → Same (keep ℕ a b) a → ℕ
outside : (Q : ℕ → Type 0) (x y : ℕ) (p : Q x) (i : 𝕀) → Same {{A = Glued ℕ Q}} (glued p y i) (glued p y i)
outside a b u = ?
outside Q x y p i = ?
Over : (a b : ℕ) → (Line a b → Type 0) → Type 0
Over : (a b : ℕ) → (Line a b → Type 0) → Type 0
Over A a = A 0
Over a b F = ℕ
Over a b F = ℕ
Over {ℓ} : (A : 𝕀 → Type ℓ) → A 0 → Type ℓ
Overℕ H = Over ℕ H
Overℕ' = Over ℕ
P (suc n) = Q (λ u. P n {u = u})
P zero = ℕ
Pairs : (a b : ℕ) → ((Line a b → Type 0) × (Line b a → Type 0)) → Type 0
Pairs a b F = ℕ
past : (a : ℕ) → Same (on a zero) (on zero a) → ℕ
past a u = ?
pasted : (h : ((C : Cat) → (X : C.Ob) → C.Hom X X) → ℕ) → P (h (λ C X. C.id))
pasted : ℕ
pasted : ℕ → ℕ
pasted = apply (λ C. k2 C (λ A f. takes2 (C.comp f f) (let h : {SHOWN} = ? in h)))
pasted h = let it : {SHOWN} = ? in it
pasted n = let z : Rc = {LITERAL} in ?
path : (K : Cat) (p : (i : 𝕀) → Cat [ i = 0 ↦ K ]) (i : 𝕀) (x : (p i).Ob) → P ((p i).id {{X = x}}) → ℕ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
path K p i x h = h
pd n = n
Pick (suc n) = Type ℓ
Pick a b z = ℕ
Pick zero = Type ℓ
Pk : ℕ → Type 0
Pk n = ℕ
plus (suc n) m = suc (plus n m)
plus zero m = m
Pth A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
pub Big2 : {A : Type 0} (pad : ℕ) (x : A) (pad2 : ℕ) → Type 0
pub both {ℓ} : {A : Type ℓ} → (a : A) → {m : ℕ} → P m → A
pub dash : (n : ℕ) → { -m : ℕ} → P -m → ℕ
pub data P : ℕ → Type 0 where
pub data Tg (n : ℕ) : Type 0 where
pub data Tg (n : ℕ) : Type 0 where
pub data ℕ : Type 0 where
pub data 𝔹 : Type 0 where
pub f2 : (g : Tg zero → ℕ) {m : ℕ} (x : Tg m) → ℕ
pub f3 : (g : Tg zero → ℕ) (x : Tg zero) → ℕ
pub g1 : {n : ℕ} (y : Tg n) → ℕ
pub G2 : (k m : ℕ) → Type 0
pub h1 : (y : Tg zero) → ℕ
pub inside : (f : (a : ℕ) → P a) → {m : ℕ} → P m → (b : ℕ) → P b
pub k : (n : ℕ) → {m : ℕ} → P m → ℕ
pub K : (𝔹 → ℕ) → Type 0
pub lead : {m : ℕ} → (n : ℕ) → P m → P n → ℕ
pub lib' : Tg zero
pub none : (n : ℕ) → P n → ℕ
pub pd : ℕ → ℕ
pub record R : Type 1 where
pub S : {A : Type 0} (x y : A) → ℕ
pub spelled : (n : ℕ) → P n → {n : ℕ} → P n → ℕ
pub twice : {n : ℕ} → P n → {n : ℕ} → P n → ℕ
Q c x = P (c.id {{X = x}})
r1 : (a b : ℕ) (e : a ≡ b) (y : Tg a) → G1 y
r1 a b e y = rw e ?
record Cat : Type 1 where
record Cat : Type 1 where
record Cat : Type 1 where
record Cat : Type 1 where
record Cat : Type 1 where
record Cat : Type 1 where
record Cat : Type 1 where
record Cat : Type 1 where
record D0 : Type 1 where
record E0 : Type 1 where
record Fam (a b : ℕ) : Type 1 where
record Fam : Type 1 where
record Fun (𝒞 : Cat) : Type 0 where
record Holds {{A : Type 0}} (a : A) : Type 1 where
record Late : Type 0 where
record Mag (A : Type 0) : Type 0 where
record Mag (M : Type 0) : Type 0 where
record Ord : Type 1 where
record Over (Ob : Type 0) (Hom : Ob → Ob → Type 0) : Type 0 where
record Over (Ob : Type 0) (Hom : Ob → Ob → Type 0) : Type 0 where
record Par (A : Type 0) : Type 0 where
record Par (A : Type 1) : Type 1 where
record Picks : Type 1 where
record Pt : Type 1 where
record R : Type 0 where
record R : Type 1 where
record R- : Type 0 where
record Rc : Type 1 where
record Tac : Type 1 where
record Tac : Type 1 where
record Two (M : Type 0) : Type 0 where
record Two : Type 1 where
record ULift {ℓ κ} (A : Type ℓ) : Type (ℓ ⊔ κ) where
record With : Type 1 where
refused : Path H (d (record {{ g = λ a. a }})) e
refused : ℕ
refused = apply (λ C. k2 C (λ A f. takes2 (C.comp f f) f))
refused = λ _. e
result : (f : ℕ → Cat) (x : (f zero).Ob) → Q (f zero) x → P ((f zero).id {{X = x}}) → ℕ
result f x computed quoted = quoted
rfl = λ {{ {a} }} i. {a}
S x y = zero
same : Bx → Bx
Same : {A : Type 0} → A → A → Type 0
same : {{T : Type 1}} → T → T → ℕ
same b = elim b [ mk {{ {n} = {m} }} t ↦ b ]
same x y = zero
Same x y = ℕ
Same₁ : {{A : Type 1}} → A → A → Type 0
Same₁ x y = ℕ
Set α = α → hProp {ℓ}
Short 𝒞 = Fun 𝒞
shown-by-a-lets-name : ℕ
shown-by-a-lets-name = let T : Type 1 = Kitty in let f : (c : T) → (x : c.Ob) → (c.Hom x x → ℕ) → ℕ = λ c x k. let z : P (k c.id) = ? in zero in zero
shows : {binders} → Same (vswap a b v i) (vswap a b v i)
shows n a b v i = ?
Shut = Type ℓ
Shut {ℓ} : Type (ℓ + 1)
spelled n a b = n
Square a = (i j : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ a | j = 0 ↦ a | j = 1 ↦ a ]
stay L = λ i. L 0
stay {ℓ} : {A : Type ℓ} (L : 𝕀 → A) → Ln (L 0) (L 0)
still a = λ i. a
still {ℓ} : {A : Type ℓ} (a : A) → Ln a a
t 𝒞 X Y f s = zero
takes : (C : Cat) (A : C.Ob) (f : C.Hom A A) → Same (C.comp f f) f → ℕ
Takes : (i : 𝕀) → ([ i = 0 ] → ℕ) → Type 0
Takes : (Type 0 → Type 0) → Type 0
takes C A f u = zero
Takes F = ℕ
Takes i u = ℕ
takes2 : {{T : Type 0}} → (x : T) → Same x x → ℕ
takes2 x s = zero
the : (A : Type 0) → A → A
the A a = a
the-cat : ℕ → Cat → Cat
the-cat : ℕ → Cat → Cat
the-cat n C = C
the-cat n C = C
the-faces-of-a-case (lp i) = ?
the-faces-of-a-case : S → Rc
the-faces-of-a-case b0 = record {{ g = λ a. a }}
the-faces-of-a-case b1 = record {{ g = λ a. a }}
then : ℕ → ℕ → ℕ
then a b = zero
through-another : ℕ
through-another = apply2 (λ C D. then (same C D) (k2 C (λ A f. takes2 (C.comp f f) ?)))
through-the-other : ℕ
through-the-other = apply2 (λ D C. then (same C D) (k2 C (λ A f. takes2 (C.comp f f) ?)))
tom : Cat → Kitty
tom C = C
top : (m : ℕ) → m ≤ m
top m = ?
twice a b = zero
Twice C A f = Same (C.comp f f) f
Twin = Two
Two : (a b : ℕ) → (Line a b → Line b a → Type 0) → Type 0
Two A = A
Two a b F = ℕ
Two {ℓ κ} : Type (ℓ ⊔ κ) → Type (ℓ ⊔ κ)
u 𝒞 F X Y f s = zero
under-a-dimension : 𝕀 → ℕ
under-a-dimension i = apply (λ C. k2 C (λ A f. takes2 (C.comp f f) ?))
unfolding H
unfolding L
unfolds : (C : Cat) (A : C.Ob) (f : C.Hom A A) → Twice C A f
unfolds C A f = ?
unsolved : (C : Cat) (A : C.Ob) (f : C.Hom A A) → ℕ
unsolved C A f = takes C A f _
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};
Wide a = ℕ
Wide {ℓ} : {A : Type ℓ} → A → Type 0
with-an-explicit-argument : (h : ((C : Cat) → (X : C.Ob) → C.Hom X X → C.Hom X X) → ℕ) → P (h (λ C X f. C.comp f f))
with-an-explicit-argument h = ?
Wrapl x = ℕ
Wrapl {{ℓ}} : {{A : Type ℓ}} → A → Type 0
written : (w : ℕ) (i : 𝕀) → Hb (bx (λ x. Foo x))
written w i = ?
x ≈ y = ℕ
x ≈ y = ℕ
{name} = ?
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
¬ A = A
¬◌ : Type 0 → Type 0
◌+◌ : ℕ → ℕ → ℕ
◌+◌ : ℕ → ℕ → ℕ
◌+◌ : ℕ → ℕ → ℕ
◌+◌ x y = x
◌∘◌ : Fn → Fn → ℕ → ℕ
◌∘◌ f g x = f (g x)
◌≈◌ : {A : Type 0} → A → A → Type 0
◌≈◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]
◌≡◌ {{A = A}} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]
◌≡◌ {{A = A}} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]
◌≤◌ : ℕ → ℕ → Type 0
◌⊕◌ : (i : 𝕀) → ℕ → ℕ [ i = 0 ↦ zero ]
◌⊕◌ : ℕ → ℕ → ℕ
◌⊕◌ i y = zero
◌⊕◌ m n = m
◌⊞◌ : ([ 0 = 0 ] → ℕ) → ℕ → ℕ
◌⊞◌ u y = y
◌▸◌ : (i : 𝕀) → [ i = 0 ] → ℕ
◌▸◌ i = zero
◌◂◌ : [ 0 = 0 ] → ℕ → ℕ
◌◂◌ n = n
⟦ n ⟧ = ℕ
⟦◌⟧ : ℕ → Type 0
