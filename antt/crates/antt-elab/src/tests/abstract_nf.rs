





























                           abbrev Contr : (C : Type 1) → Type 1\nContr C = (c : C) × ((x : C) → Path C x c)\n\n\
                           abbrev Contr : (C : Type 1) → Type 1\nContr C = (c : C) × ((x : C) → Path C x c)\n\n\
                           abbrev f12 : Rc → Rd\nf12 r = record { h = λ A a. r.g a }\n\n\
                           abbrev f12 : Rc → Rd\nf12 r = record { h = λ A a. r.g a }\n\n\
                           abbrev f21 : Rd → Rc\nf21 r = record { g = λ {A} a. r.h A a }\n\n";
                           abbrev Fib : (A C : Type 1) (f : A → C) (c : C) → Type 1\nFib A C f c = (a : A) × Path C (f a) c\n\n\
                           abbrev Fib : (A C : Type 1) (f : A → C) (c : C) → Type 1\nFib A C f c = (a : A) × Path C (f a) c\n\n\
                           abbrev Same : {A : Type 1} → A → Type 1\nSame {A = A} a = A\n\nabbrev Same2 : {A : Type 2} → A → Type 2\nSame2 {A = A} a = A\n\n\
                           record Box (R : Type 1) : Type 1 where\n  v : R\n\nrecord Dp : Type 2 where\n  T : Type 1\n  w : T\n\n\
                           record Pk (X Y : Type 1) : Type 1 where\n  a : X\n  b : Y\n\n\
                           record R1 : Type 1 where\n  k : {A : Type 0} → A → A\n\nrecord R2 : Type 1 where\n  k : (A : Type 0) → A → A\n\n\
                           sealed : Path (Type 1) Rd Rc\nsealed = ?\n\n";
                       abbrev idFam : Fam\nidFam = record { F = λ X. X ; map = λ f x. f x }\n\n";
                       pub map : {X Y : Type 0} → (X → Y) → F X → F Y\n\n\
                 abbrev swap : Box → Box\nswap (box ⦃n⦄ m) = box ⦃n = m⦄ n\n";
                ..CheckOptions::on(stack)
                ..CheckOptions::on(stack)
                .expect("small");
                .normal_form_keeping_proofs("asked", (usize::MAX, false))
                abbrev alg : Alg ℕ ℕ\nalg = record { op = λ f x. f x }\n";
                abbrev clash : {T : Type 0} → T → Type 0\nclash x = T2\n\n\
                abbrev Contr : (C : Type 1) → Type 1\nContr C = (c : C) × ((x : C) → Path C x c)\n\n\
                abbrev dead : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → [ i = 0 ] → {A : Type 0} → A → A\ndead i x = x\n";
                abbrev f : {_ : U} → ℕ → {_ : U} → D → D\nf n (d m) = d n\n";
                abbrev f12 : Rc → Rd\nf12 r = record { h = λ A a. r.g a }\n\n\
                abbrev famOf : {A : Type 0} → A → Fam × ℕ\nfamOf a = (idFam , zero)\n\n\
                abbrev Fib : (A C : Type 1) (f : A → C) (c : C) → Type 1\nFib A C f c = (a : A) × Path C (f a) c\n\n\
                abbrev g : (n : ℕ) {A : Type 0} → A → A\ng = h\n\n\
                abbrev g2 : (n : ℕ) {A B : Type 0} → A → B → A\ng2 = h2\n";
                abbrev g3 : (n m : ℕ) {A : Type 0} → A → A\ng3 = h3\n\n\
                abbrev given : Type 0\ngiven = Takes (λ M f. M.map f)\n";
                abbrev h2 : (n : ℕ) (A B : Type 0) → A → B → A\n\
                abbrev h3 : (n m : ℕ) (A : Type 0) → A → A\n\
                abbrev idFam : Fam\nidFam = record { F = λ X. X ; map = λ f x. f x }\n\n\
                abbrev lift : (M : Fam) → (ℕ → ℕ) → M.F ℕ → M.F ℕ\nlift M f = M.map f\n\n\
                abbrev more : {A : Type 0} → Fun A\nmore = λ x. x\n";
                abbrev renamed : {A : Type 0} → A → A\nrenamed = λ {A = B} x. x\n";
                abbrev Same : {A : Type 1} → A → Type 1\nSame {A = A} a = A\n\n\
                abbrev Short : Type 1\nShort = Fam\n\nabbrev short : Short\nshort = idFam\n\n\
                abbrev t : (c : (y : Rd) → Contr (Fib Rc Rd f12 y)) (i : 𝕀) → \
                abbrev two : (i j : 𝕀) → [ i = 0 ∨ i = 1 ] → [ j = 0 ∨ j = 1 ] → {A B : Type 0} → A → B → A\ntwo i j x y = x\n\n\
                abbrev via : (ℕ → ℕ) → held.F ℕ → held.F ℕ\nvia = held.map\n";
                allow_holes: true,
                allow_holes: true,
                assert!(stands, "{} in\n{text}", d.name);
                format!("{above}given : {ty}\ngiven = {value}\n\nasked : {ty}\nasked = given\n");
                h n = elim n [ zero ↦ λ A x. x | suc m ↦ λ A x. x ]\n\n\
                h2 n = elim n [ zero ↦ λ A B a b. a | suc m ↦ λ A B a b. a ]\n\n\
                h3 n = elim n [ zero ↦ λ m A x. x | suc k ↦ λ m A x. x ]\n\n\
                held : Fam\nheld = ?\n\n\
                let stands = matches!(d.status, Status::Admitted | Status::HasHoles);
                pub map : {X Y : Type 0} → (X → Y) → F X → F Y\n\n\
                pub map : {X Y : Type 0} → (X → Y) → F X → F Y\n\n\
                pub map : {X Y : Type 0} → (X → Y) → F X → F Y\n\n\
                record Alg (C D : Type 0) : Type 1 where\n  pub op : {X : Type 0} → (X → C) → X → C\n\n\
                Same {A = V i Rc Rd (f12, c)} (vin i (record { g = λ a. a }) (record { h = λ A a. a })) → ℕ\nt c i u = zero\n";
                Takes : ((M : Fam) → (ℕ → ℕ) → M.F ℕ → M.F ℕ) → Type 0\nTakes = ?\n\n\
                two : ℕ\ntwo = suc (suc zero)\n\nfour : ℕ\nfour = double two\n";
             [ i = j ↦ m. hcom 0 m (coe 0 i (l. p l) (record { k = λ a. a })) [ j = 0 ↦ n. record { k = λ a. a } ] ]) → ℕ\nt p i j u = zero\n",
             [ i = j ↦ m. hcom 0 m (coe 0 i (l. p l) (record { k = λ a. a })) \
             [ i = j ∧ i = 1 ↦ record { k = λ A a. a } | i = 0 ∧ (j = 1 ∨ j = 1) ↦ record { k = λ A a. a } ]) → ℕ\nt p u = zero\n",
             [ k = l0 ↦ n. coe 0 i (l. p l) (record { k = λ a. a }) | j = 0 ↦ n. record { k = λ a. a } ] ]) → ℕ\nt p i j k l0 u = zero\n",
             abbrev Contr : (C : Type 1) → Type 1\nContr C = (c : C) × ((x : C) → Path C x c)\n\n\
             abbrev Eqv : (A C : Type 1) → Type 1\nEqv A C = (f : A → C) × ((c : C) → Contr (Fib A C f c))\n\n\
             abbrev fa : A zero → ℕ\nfa (a0 _ k) = k\nfa (ab _ b k) = k\n",
             abbrev iz : I zero → ℕ\niz (mk _ {m = m} e) = m\n",
             abbrev pe2 : (n : ℕ) → Ix n → Path (Type 1) (G n) (G n)\npe2 n ix0 = λ _. Rc\npe2 n ix1 = λ _. Rd\n\n\
             abbrev Pick : B → Type 0\nPick yes = ℕ × ℕ\nPick no = ℕ\n\n\
             abbrev po : (p : Path (Type 1) Rc Rd) → Od → Path (Type 1) Rc Rd\npo p (os e) = p\n\n\
             abbrev sumz : W zero → ℕ\nsumz (w0 _) = zero\nsumz (ws _ w k) = suc (sumz w)\n",
             abbrev t : (e : Eqv Fam Fam) (i : 𝕀) → V i Fam Fam e\nt e i = vin i idFam (e.0 idFam)\n",
             abbrev t : (i : 𝕀) → H\nt i = hcom 0 1 (d idFam) [ i = 0 ↦ j. d idFam | i = 1 ↦ j. d idFam ]\n",
             abbrev t : (i : 𝕀) → Same {A = Wrap Fam} (coe 0 i (_. Wrap Fam) (wrap (record { F = λ X. X ; map = λ f x. f x }))) → ℕ\nt i u = zero\n",
             abbrev t : (p : Path (Type 1) Rc Rd) (o : Od) → Same {A = Rd} (coe 0 1 (l. po p o l) (record { g = λ a. a })) → ℕ\nt p o u = zero\n",
             abbrev t : (p : Path (Type 1) Rc Rd) → Same2 {A = Type 1} ((i : 𝕀) → At p i [ i = 0 ↦ record { g = λ a. a } ]) → ℕ\nt p u = zero\n",
             abbrev t : (p q : Path (Type 1) Rc Rd) (n : ℕ) → Same {A = Rd} (coe 0 1 (l. pe p q n l) (record { g = λ a. a })) → ℕ\nt p q n u = zero\n",
             abbrev t : (p q : Path (Type 1) Rc Rd) → Same {A = Rd} (coe 0 1 (l. pe p q zero l) (record { g = λ a. a })) → ℕ\nt p q u = zero\n",
             abbrev t : (q : Path ℕ zero zero) (i : 𝕀) → Vx (q i)\nt q i = coe 0 i (l. Vx (q l)) (vc (record { g = λ a. a }))\n",
             abbrev t : (r : Rc) → Same0 {A = ℕ} ((let k : ℕ = zero in let x : Rc = r in x).g zero) → ℕ\nt r u = zero\n",
             abbrev t : (r : Rc) → Same0 {A = ℕ} ((let x : Rc = hcom 0 1 r [ ] in x).g zero) → ℕ\nt r u = zero\n",
             abbrev t : (v : Ix zero) → Same {A = Rc} (coe 0 1 (l. pe2 zero v l) (record { g = λ a. a })) → ℕ\nt v u = zero\n",
             abbrev t : Both (let S : Type 1 = Rd in zero) {A = Rc} (let R : Type 1 = Rc in coe 0 1 (x. R) (record { g = λ a. a })) → ℕ\nt u = zero\n",
             abbrev t : Same {A = Fam} (let n : ℕ = zero in record { F = λ X. X ; map = λ f x. f x }) → ℕ\nt u = zero\n",
             abbrev t : Same {A = R1} (let m : ℕ = zero in let x : G m = record { k = λ a. a } in x) → ℕ\nt u = zero\n",
             abbrev t : Same {A = R1} (let x : FT (nd lf lf (suc zero)) = record { k = λ a. a } in x) → ℕ\nt u = zero\n",
             abbrev t : Same {A = R2} (let x : G (suc zero) = record { k = λ A a. a } in x) → ℕ\nt u = zero\n",
             abbrev t : Same {A = Rc} (let x : dd1.T = record { g = λ a. a } in x) → ℕ\nt u = zero\n",
             abbrev t : Same {A = Rc} (let x : F (suc zero) = record { g = λ a. a } in x) → ℕ\nt u = zero\n",
             abbrev t : Same {A = Rc} (let x : F zero = record { g = λ a. a } in x) → ℕ\nt u = zero\n",
             abbrev t : Same {A = Rc} (let x : H (mk2 zero (suc zero)) = record { g = λ a. a } in x) → ℕ\nt u = zero\n",
             abbrev t : Same {A = Re} (record { m = let j : ℕ = zero in λ n a. a }) → ℕ\nt u = zero\n",
             abbrev t : Same {A = Re} (record { m = λ a. hcom 0 1 (λ b g x. g x) [ ] }) → ℕ\nt u = zero\n",
             abbrev t : Same0 {A = ℕ} (let d0 : Dp = record { T = Rc ; w = record { g = λ a. a } } in d0.w.g zero) → ℕ\nt u = zero\n",
             abbrev t : Same0 {A = ℕ} (let t0 : (X : Type 1) × X = (Rc, record { g = λ a. a }) in t0.1.g zero) → ℕ\nt u = zero\n",
             abbrev t : Same2 {A = Dd} (let Z : Type 1 = Rc in dp Z (record { g = λ a. a })) → ℕ\nt u = zero\n",
             abbrev t : Type 0\nt = Takes {M = idFam} (tag idFam)\n",
             abbrev usez : T zero → ℕ\nusez (tt _ v) = v\n",
             data B : ℕ → Type 0 where\n    b0 : (n : ℕ) → ℕ → B n\n    ba : (n : ℕ) → A n → ℕ → B n\n\n\
             data I : ℕ → Type 0 where\n  mk : (n : ℕ) {m : ℕ} → Eq ℕ m m → I n\n\n\
             f i = [ i = 0 ↦ λ b g x. x | i = 1 ↦ λ b g x. g x ]\n";
             inner : B → B\ninner b = b\n\nabbrev outer : B → B\nouter b = inner b\n\n\
             p : Pick (outer yes)\n{line}p = (zero, zero)\n"
             Same {A = R1} (coe 0 1 (l. (coe 0 1 (m. Path (Type 1) (e m) (f m)) p) l) (record { k = λ A a. a })) → ℕ\nt e f p u = zero\n",
             t c i = vin i (record { g = λ a. a }) (record { h = λ A a. a })\n",
             t c i = vin i (record { h = λ A a. a }) (record { g = λ a. a })\n",
             t p = (i j : 𝕀) → p j [ j = 1 ∧ i = 0 ↦ record { k = λ a. a } | i = j ∧ i = 0 ↦ record { k = λ A a. a } ]\n",
             t p s = (i : 𝕀) → Pk (p i) (s i) [ i = 0 ↦ record { a = record { g = λ a. a } ; b = record { h = λ A a. a } } ]\n",
            " | ab n b k ↦ λ q. ",
            " | ws n (w → hw) k ↦ λ q. ",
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
            "",
            "",
            "",
            "",
            "",
            "#",
            "(#, #)",
            "(coe 0 1 (l. p l) r).g {A = ℕ} zero".to_string(),
            "(fcoe i 0 (l. Vx zero) (vc record {g = λ {A} x. ",
            "(i j : 𝕀) → Fam [ i = 0 ↦ # | j = 0 ↦ # ]",
            "(s 0).g {A = ℕ} zero".to_string(),
            "[ j = 0 ↦ n. record {k = λ {A} a. a} ]".to_string(),
            "[ mk n {m = m} e ↦ λ q. ",
            "[ tt n v ↦ λ q. ",
            "abbrev At : (p : Path (Type 1) Rc Rd) (i : 𝕀) → Type 1\nAt p i = p i\n\n\
            "abbrev Both : ℕ → {A : Type 1} → A → Type 1\nBoth n {A = A} a = A\n\n\
            "abbrev dd1 : Dp\ndd1 = record { T = Rc ; w = record { g = λ a. a } }\n\n\
            "abbrev F : ℕ → Type 1\nF zero = Rc\nF (suc n) = Rd\n\n\
            "abbrev F : ℕ → Type 1\nF zero = Rd\nF (suc n) = Rc\n\n\
            "abbrev Fib : (A C : Type 1) (f : A → C) (c : C) → Type 1\nFib A C f c = (a : A) × Path C (f a) c\n\n\
            "abbrev G : ℕ → Type 1\nG zero = R1\nG (suc n) = R2\n\n\
            "abbrev G : ℕ → Type 1\nG zero = R1\nG (suc n) = R2\n\n\
            "abbrev pe : (p q : Path (Type 1) Rc Rd) → ℕ → Path (Type 1) Rc Rd\npe p q zero = p\npe p q (suc n) = q\n\n\
            "abbrev pe : (p q : Path (Type 1) Rc Rd) → ℕ → Path (Type 1) Rc Rd\npe p q zero = p\npe p q (suc n) = q\n\n\
            "abbrev Same : {A : Type 1} → A → Type 1\nSame {A = A} a = A\n\n\
            "abbrev Same : {A : Type 1} → A → Type 1\nSame {A = A} a = A\n\ndata Wrap (A : Type 1) : Type 1 where\n  wrap : A → Wrap A\n\n\
            "abbrev Same : {A : Type 1} → A → Type 1\nSame {A = A} a = A\n\nrecord Re : Type 1 where\n  m : (n : ℕ) → {A : Type 0} → A → A\n\n\
            "abbrev Same : {A : Type 1} → A → Type 1\nSame {A = A} a = A\n\nrecord Re : Type 1 where\n  m : ℕ → ℕ → {A : Type 0} → (A → A) → A → A\n\n\
            "abbrev Same0 : {A : Type 0} → A → Type 0\nSame0 {A = A} a = A\n\n\
            "abbrev Same0 : {A : Type 0} → A → Type 0\nSame0 {A = A} a = A\n\n\
            "abbrev Same0 : {A : Type 0} → A → Type 0\nSame0 {A = A} a = A\n\n\
            "abbrev Same0 : {A : Type 0} → A → Type 0\nSame0 {A = A} a = A\n\n\
            "abbrev t : (c : (y : Rc) → Contr (Fib Rd Rc f21 y)) (i : 𝕀) → V i Rd Rc (f21, c)\n\
            "abbrev t : (c : (y : Rd) → Contr (Fib Rc Rd f12 y)) (i : 𝕀) → V i Rc Rd (f12, c)\n\
            "abbrev t : (c : (y : Rd) → Contr (Fib Rc Rd f12 y)) → Same {A = Rc} (coe 1 0 (l. V l Rc Rd (f12, c)) (record { h = λ A a. a })) → ℕ\nt c u = zero\n",
            "abbrev t : (c : (y : Rd) → Contr (Fib Rc Rd f12 y)) → Same {A = Rd} (coe 0 1 (l. V l Rc Rd (f12, c)) (record { g = λ a. a })) → ℕ\nt c u = zero\n",
            "abbrev t : (e : Path (Type 1) R1 R2) (f : Path (Type 1) R2 R1) (p : Path (Type 1) (e 0) (f 0)) → \
            "abbrev t : (i : 𝕀) → Fam [ i = 0 ↦ record { F = λ X. X ; map = λ f x. f x } ] → ℕ\nt i u = zero\n",
            "abbrev t : (p : Path (Type 1) R1 R2) (i j : 𝕀) → Same {A = p i} (hcom 0 1 (coe 0 i (l. p l) (record { k = λ a. a })) \
            "abbrev t : (p : Path (Type 1) R1 R2) (i j k l0 : 𝕀) → Same {A = p i} (hcom 0 1 (coe 0 i (l. p l) (record { k = λ a. a })) \
            "abbrev t : (p : Path (Type 1) R1 R2) → Same2 {A = Type 1} ((i j : 𝕀) → p j \
            "abbrev t : (p : Path (Type 1) R2 R1) → Type 1\n\
            "abbrev t : (p : Path (Type 1) Rc Rd) (s : (i : 𝕀) → p i) → ℕ\nt p s = (s 0).g zero\n",
            "abbrev t : (p : Path (Type 1) Rc Rd) (s : Path (Type 1) Rd Rc) → Type 1\n\
            "abbrev t : (p : Path (Type 1) Rc Rd) → Rc\nt p = coe 1 0 (l. p l) (record { h = λ A a. a })\n",
            "abbrev t : (p : Path (Type 1) Rc Rd) → Rd\nt p = coe 0 1 (l. p l) (record { g = λ a. a })\n",
            "abbrev t : (p : Path (Type 1) Rc Rd) → Same {A = Box Rd} (coe 0 1 (l. Box (p l)) (record { v = record { g = λ a. a } })) → ℕ\nt p u = zero\n",
            "abbrev t : (p : Path (Type 1) Rc Rd) → Same {A = Rd} (let h : Path (Type 1) Rc Rd = hcom 0 1 p [ ] in coe 0 1 (l. h l) (record { g = λ a. a })) → ℕ\nt p u = zero\n",
            "abbrev t : (p : Path (Type 1) Rc Rd) → Same {A = Rd} (let h : Path (Type 1) Rc Rd = λ i. p i in coe 0 1 (l. h l) (record { g = λ a. a })) → ℕ\nt p u = zero\n",
            "abbrev t : (p : Path (Type 1) Rc Rd) → Same2 {A = Type 1} ((i : 𝕀) → p i [ 0 = i ↦ record { g = λ a. a } ]) → ℕ\nt p u = zero\n",
            "abbrev t : (p : Path (Type 1) Rc Rd) → Same2 {A = Type 1} ((i j : 𝕀) → p j [ j = i ∧ i = 0 ↦ record { g = λ a. a } ]) → ℕ\nt p u = zero\n",
            "abbrev t : (p : Path (Type 1) Rc Rd) → Type 1\nt p = (i : 𝕀) → p i [ i = 0 ↦ record { g = λ a. a } ]\n",
            "abbrev t : (p : Path (Type 1) Rc Rd) → Type 1\nt p = (i : 𝕀) → p i [ i = 0 ↦ record { g = λ a. a } | i = 1 ↦ record { h = λ A a. a } ]\n",
            "abbrev t : (p : Path (Type 1) Rc Rd) → Type 1\nt p = (i j : 𝕀) → p j [ i = 0 ∧ j = 0 ↦ record { g = λ a. a } ]\n",
            "abbrev t : (p : Path (Type 1) Rc Rd) → Type 1\nt p = (i j : 𝕀) → p j [ i = j ∧ i = 0 ↦ record { g = λ a. a } ]\n",
            "abbrev t : (p : Path (Type 1) Rc Rd) → Type 1\nt p = (i j k : 𝕀) → p i [ i = j ∧ j = k ∧ k = 0 ↦ record { g = λ a. a } ]\n",
            "abbrev t : (p : Path (Type 1) Rd Rc) (r : Rd) → ℕ\nt p r = (coe 0 1 (l. p l) r).g zero\n",
            "abbrev t : (pf : ℕ → Path (Type 1) Rc Rd) → Rd\nt pf = coe 0 1 (l. pf zero l) (record { g = λ a. a })\n",
            "abbrev t : (q : Path (Type 2) (Path (Type 1) Rc Rd) (Path (Type 1) Rc Rd)) (p : q 0) → Same {A = Rd} (coe 0 1 (l. (coe 0 1 (m. q m) p) l) (record { g = λ a. a })) → ℕ\nt q p u = zero\n",
            "abbrev t : (r : record { p : Path (Type 1) Rc Rd }) → Rd\nt r = coe 0 1 (l. r.p l) (record { g = λ a. a })\n",
            "abbrev t : (s : Path (Type 1) Rd Rc) → Type 1\nt s = (i : 𝕀) → s i [ i = 1 ↦ record { g = λ a. a } ]\n",
            "abbrev t : (s4 : (i j : 𝕀) → Type 1 [ i = 0 ∧ (j = 0 ∨ j = 1) ↦ Rc | i = 1 ↦ Rd ]) → Same {A = s4 1 0} (coe 0 1 (l. s4 l 0) (record { g = λ a. a })) → ℕ\nt s4 u = zero\n",
            "abbrev t : (s5 : (i j : 𝕀) → Type 1 [ (i = 1 ∧ j = 0) ∨ i = 1 ↦ Rd | i = 0 ↦ Rc ]) → Same {A = s5 1 0} (coe 0 1 (l. s5 l 0) (record { g = λ a. a })) → ℕ\nt s5 u = zero\n",
            "abbrev t : (so : (i j : 𝕀) → Type 1 [ i = 0 ∨ j = 0 ↦ Rc ]) → Same {A = so 1 1} (coe 0 1 (l. so l l) (record { g = λ a. a })) → ℕ\nt so u = zero\n",
            "abbrev t : (sq : (i j : 𝕀) → Type 1 [ i = 0 ↦ Rc | i = 1 ↦ Rd ]) → Same {A = Rc} (coe 1 0 (l. sq 0 l) (record { g = λ a. a })) → ℕ\nt sq u = zero\n",
            "abbrev t : (sw : (i j : 𝕀) → Type 1 [ i = 0 ∨ i = 1 ↦ [ i = 0 ↦ Rd | i = 1 ↦ Rc ] ]) → Same {A = sw 0 0} (coe 1 0 (l. sw l 0) (record { g = λ a. a })) → ℕ\nt sw u = zero\n",
            "abbrev t : (φ : 𝔽) (p : Path (Type 1) R1 R2) → Same {A = R2} (let q : Path (Type 1) R1 R2 [ φ ↦ p ] = p in coe 0 1 (l. q l) (record { k = λ a. a })) → ℕ\nt φ p u = zero\n",
            "abbrev t : (φ : 𝔽) (p : Path (Type 1) Rc Rd) (qs : Path (Type 1) Rc Rd [ φ ↦ p ]) → Same {A = Rd} (coe 0 1 (l. qs l) (record { g = λ a. a })) → ℕ\nt φ p qs u = zero\n",
            "abbrev t : Path Fam idFam idFam\nt = λ i. idFam\n",
            "abbrev t : Rd\nt = coe 1 0 (l. sealed l) (record { g = λ a. a })\n",
            "abbrev t : Same {A = (let d0 : Dp = record { T = Rc ; w = record { g = λ a. a } } in d0).T} (record { g = λ a. a }) → ℕ\nt u = zero\n",
            "abbrev t : Same {A = let d0 : Dp = record { T = Rc ; w = record { g = λ a. a } } in d0.T} (record { g = λ a. a }) → ℕ\nt u = zero\n",
            "abbrev t : Same {A = let R : Type 1 = Rc in R} (record { g = λ a. a }) → ℕ\nt u = zero\n",
            "abbrev t : Same {A = let t0 : Type 1 × Type 1 = (Rc, Rd) in t0.0} (record { g = λ a. a }) → ℕ\nt u = zero\n",
            "abbrev t : Same {A = Rc} (let e : record { D : Dp } = record { D = record { T = Rc ; w = record { g = λ a. a } } } in let x : e.D.T = record { g = λ a. a } in x) → ℕ\nt u = zero\n",
            "abbrev t : Same {A = Rc} (let R : Type 1 = Rc in coe 0 1 (_. R) (record { g = λ a. a })) → ℕ\nt u = zero\n",
            "abbrev t : Same {A = Rc} (let R : Type 1 = Rc in let x : R = record { g = λ a. a } in x) → ℕ\nt u = zero\n",
            "abbrev t : Same {A = Rc} (let t0 : Type 1 × Type 1 = (Rd, Rc) in let x : t0.1 = record { g = λ a. a } in x) → ℕ\nt u = zero\n",
            "abbrev t : Same {A = Rc} (let X : Type 1 = Rc in let d0 : Dp = record { T = X ; w = record { g = λ a. a } } in let X : Type 1 = Rd in let x : d0.T = record { g = λ a. a } in x) → ℕ\nt u = zero\n",
            "abbrev t : Same {A = Rd} (let R : Type 1 = Rc in let R : Type 1 = Rd in let x : R = record { h = λ A a. a } in x) → ℕ\nt u = zero\n",
            "abbrev t : Same2 {A = Dp} (record { T = let k : ℕ = zero in Rc ; w = record { g = λ a. a } }) → ℕ\nt u = zero\n",
            "abbrev t : Type 1\nt = (i j : 𝕀) → Fam [ i = 0 ↦ idFam | j = 0 ↦ idFam ]\n",
            "abbrev t : Type 1\nt = Path Fam idFam idFam\n",
            "abbrev t : ℕ → Fam\nt n = elim n [ zero ↦ idFam | suc m ↦ idFam ]\n",
            "abbrev To : Type 1 → Type 1\nTo A = ℕ → A\n\nabbrev t : To Fam\nt = λ n. idFam\n",
            "abbrev Two : Type 1 → Type 1\nTwo A = A × A\n\nabbrev t : Two Fam\nt = (idFam , idFam)\n",
            "abbrev v : {behind} [ j = 0 ∨ j = 1 ] → ℕ\nv i j φ a b = [ φ ↦ [ j = 0 ↦ a | j = 1 ↦ b ] ]\n"
            "coe 0 1 (l. q l) record {k = λ {A} a. a}".to_string(),
            "d0.w.g {A = ℕ} zero".to_string(),
            "data Dd : Type 2 where\n  dp : (X : Type 1) → X → Dd\n\n\
            "data Eq (A : Type 0) (a : A) : A → Type 0 where\n  rfl : Eq A a a\n\n\
            "data H : Type 1 where\n  d : Fam → H\n  loop : (i : 𝕀) → H [ i = 0 ↦ d idFam | i = 1 ↦ d idFam ]\n\n\
            "data Holds : Type 1 where\n  holds : Fam → Holds\n\nabbrev t : Holds\nt = holds idFam\n",
            "data Ix : ℕ → Type 0 where\n  ix0 : Ix zero\n  ix1 : Ix (suc zero)\n\nabbrev G : ℕ → Type 1\nG zero = Rc\nG (suc n) = Rd\n\n\
            "data T : Type 0 where\n  lf : T\n  nd : T → T → ℕ → T\n\nabbrev FT : T → Type 1\nFT lf = R2\nFT (nd a b zero) = R2\nFT (nd a b (suc n)) = R1\n\n\
            "data T : ℕ → Type 0 where\n  tt : (n : ℕ) → ℕ → T n\n\n\
            "data Tag : Fam → Type 1 where\n  tag : (M : Fam) → Tag M\n\nTakes : {M : Fam} → Tag M → Type 0\nTakes = ?\n\n\
            "data Two2 : Type 0 where\n  mk2 : ℕ → ℕ → Two2\n\nabbrev H : Two2 → Type 1\nH (mk2 zero b) = Rc\nH (mk2 (suc n) b) = Rd\n\n\
            "data Vx : ℕ → Type 1 where\n  vc : Rc → Vx zero\n\n\
            "data W : ℕ → Type 0 where\n  w0 : (n : ℕ) → W n\n  ws : (n : ℕ) → W n → ℕ → W n\n\n\
            "data Wrap (A : Type 1) : Type 1 where\n  wrap : A → Wrap A\n\nabbrev t : Wrap Fam\nt = wrap idFam\n",
            "data ℕ : Type 0 where\n  zero : ℕ\n\ndata B : Type 0 where\n  yes : B\n  no : B\n\n\
            "fa",
            "holds #",
            "in x).g {A = ℕ} zero".to_string(),
            "iz",
            "l) record {k = λ A a. a}".to_string(),
            "let x : FT (nd lf lf (suc zero)) = record {k = λ {A} a. a} in x".to_string(),
            "let x : G (suc zero) = record {k = λ A a. a} in x".to_string(),
            "let x : G m = record {k = λ {A} a. a} in x".to_string(),
            "let x : Rc = r in x).g {A = ℕ} zero".to_string(),
            "mutual\n  data A : ℕ → Type 0 where\n    a0 : (n : ℕ) → ℕ → A n\n    ab : (n : ℕ) → B n → ℕ → A n\n  \
            "mutual\n  data Ev : Type 0 where\n    e0 : Ev\n    es : Od → Ev\n  data Od : Type 0 where\n    os : Ev → Od\n\n\
            "Path (ℕ → ℕ × ℕ) (λ n. (n, n)) (λ n. (n, n))",
            "Path Fam # #",
            "record Has (A : Type 1) : Type 1 where\n  pub it : A\n\nabbrev t : Has Fam\nt = record { it = idFam }\n",
            "record {it = #}",
            "sumz",
            "T : Type 1\nT = Fam\n\nabbrev t : T\nunfolding T\nt = idFam\n",
            "t0.1.g {A = ℕ} zero".to_string(),
            "Takes #",
            "Takes (tag #)",
            "Takes : Fam → Type 0\nTakes = ?\n\nabbrev t : Type 0\nt = Takes idFam\n",
            "unfolding T\n",
            "usez",
            "V i Rc Rd (λ r. record {h = λ A a. r.g {A = A} a}, c)",
            "V i Rd Rc (λ r. record {g = λ {A} a. r.h A a}, c)",
            "wrap #",
            "{declared}"
            "{t}: {ty}\n{nf}"
            "| j = 0 ↦ n. record {k = λ {A} a. a} ]".to_string(),
            "λ (i : 𝕀). hcom 0 1 (d #) [ i = 0 ↦ j. d # | i = 1 ↦ j. d # ]",
            "λ (i : 𝕀). λ u. zero",
            "λ (i : 𝕀). λ u. zero",
            "λ e. λ (i : 𝕀). let x : V i Fam Fam e = vin i # (e.0 #) in x",
            "λ i n. (n, n)",
            "λ i. #",
            "λ n. #",
            "λ n. elim n as (λ x. Fam) [ zero ↦ # | suc m ↦ # ]",
            "λ u. zero",
            "λ u. zero",
            "λ u. zero",
            "↦ record {k = λ A a. a} ]".to_string(),
            "↦ record {k = λ A a. a} ]".to_string(),
            && m.contains("antt would have to unfold `")
            && m.contains("inner`, which does not unfold here")),
            (nf, c.ty(name).expect("admitted"))
            .to_string(),
            assert!(c.accepted(), "{text}");
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            assert_eq!((nf == "given", stayed), (stays, stays), "{ty}: {nf}");
            check_file_with(&text, options).ty("t").expect("admitted")
            for d in &c.decls {
            format!("(f12, c)) {EXPLICIT}"),
            format!("(f12, c)) {IMPLICIT}"),
            format!("(i : 𝕀) → At p i [ i = 0 ↦ {IMPLICIT} ]"),
            format!("(i : 𝕀) → p i [ i = 0 ↦ {IMPLICIT} ]"),
            format!(".T}} {IMPLICIT}"),
            format!("= {EXPLICIT} in x"),
            format!("[ 0 = i ↦ {IMPLICIT} ]"),
            format!("[ i = 0 ↦ {IMPLICIT} | i = 1 ↦ {EXPLICIT} ]"),
            format!("[ i = 1 ↦ {IMPLICIT} ]"),
            format!("[ j = i ∧ i = 0 ↦ {IMPLICIT} ]"),
            format!("a = {IMPLICIT}; b = {EXPLICIT}"),
            format!("coe 0 1 (l. h l) {IMPLICIT}"),
            format!("coe 0 1 (l. h l) {IMPLICIT}"),
            format!("coe 0 1 (l. p l) {IMPLICIT}"),
            format!("coe 0 1 (l. pe p q n l) {IMPLICIT}"),
            format!("coe 0 1 (l. pe p q zero l) {IMPLICIT}"),
            format!("coe 0 1 (l. pe2 zero v l) {IMPLICIT}"),
            format!("coe 0 1 (l. pf zero l) {IMPLICIT}"),
            format!("coe 0 1 (l. po p o l) {IMPLICIT}"),
            format!("coe 0 1 (l. qs l) {IMPLICIT}"),
            format!("coe 0 1 (l. r.p l) {IMPLICIT}"),
            format!("coe 0 1 (l. s4 l 0) {IMPLICIT}"),
            format!("coe 0 1 (l. s5 l 0) {IMPLICIT}"),
            format!("coe 0 1 (l. so l l) {IMPLICIT}"),
            format!("coe 0 1 (x. R) {IMPLICIT}"),
            format!("coe 1 0 (l. p l) {EXPLICIT}"),
            format!("coe 1 0 (l. sealed l) {IMPLICIT}"),
            format!("coe 1 0 (l. sq 0 l) {IMPLICIT}"),
            format!("coe 1 0 (l. sw l 0) {IMPLICIT}"),
            format!("dp Z {IMPLICIT}"),
            format!("in d0.T}} {IMPLICIT}"),
            format!("in R}} {IMPLICIT}"),
            format!("in t0.0}} {IMPLICIT}"),
            format!("l) {IMPLICIT}"),
            format!("let x : d0.T = {IMPLICIT} in x"),
            format!("let x : dd1.T = {IMPLICIT} in x"),
            format!("let x : e.D.T = {IMPLICIT} in x"),
            format!("let x : F (suc zero) = {IMPLICIT} in x"),
            format!("let x : F zero = {IMPLICIT} in x"),
            format!("let x : H (mk2 zero (suc zero)) = {IMPLICIT} in x"),
            format!("let x : R = {IMPLICIT} in x"),
            format!("let x : t0.1 = {IMPLICIT} in x"),
            format!("R) {IMPLICIT}"),
            format!("record {{v = {IMPLICIT}}}"),
            format!("w = {IMPLICIT}"),
            format!("↦ {IMPLICIT} ]"),
            format!("↦ {IMPLICIT} ]"),
            format!("↦ {IMPLICIT} ]"),
            let (nf, left) = c
            let c = check_file(&text, stack);
            let c = check_file_with(&text, options);
            let nf = c.normal_form(name).expect("within the limits");
            let options = CheckOptions {
            let options = CheckOptions {
            let stayed = left == crate::session::Left::Proofs;
            let text =
            nf.contains(&holds) || ty.contains(&holds),
            printed.replace('#', LITERAL),
            read_back_unfolding(&format!("{FAM}{declared}"), "", unfolding, "t"),
            true,
            }
            };
            };
         [ zero ↦ λ A' B' a b. a | suc m ↦ λ A' B' a b. a ]) A B"
        "abbrev v : (i : 𝕀) → [ i = 0 ] → (([ i = 1 ] → ℕ) [ ])\nv i = [ i = 0 ↦ [ ] ]\n"
        "mod _ {A : Type 0} (a : A) where\n  abbrev pick : {B : Type 0} → B → A\n  pick b = a\n";
        "record {F = λ X. X; map = λ {X} {Y} f x. f x}"
        "record {F = λ X. X; map = λ {X} {Y} f x. f x}"
        "Takes (λ M f. M.map {X = ℕ} {Y = ℕ} f)"
        "{nf}"
        "{said:?}"
        "λ (i : 𝕀) (φ : 𝔽). λ {A} x. x"
        "λ (i : 𝕀). [ i = 0 ↦ λ b {A} g x. x | i = 1 ↦ λ b {A} g x. g x ]"
        "λ (i : 𝕀). λ {A}. [ i = 0 ↦ λ x. x | i = 1 ↦ [ ] ]"
        "λ (i : 𝕀). λ {A}. [ i = 0 ↦ λ x. x | i = 1 ↦ λ x. x ]"
        "λ f. f record {F = λ X. X; map = λ {X} {Y} f' x. f' x}"
        "λ M f. M.map {X = ℕ} {Y = ℕ} f"
        "λ n {A} {B}. (elim n as (λ x. (A' : Type 0) → (B' : Type 0) → A' → B' → A') \
        "λ n {A}. (elim n as (λ x. (A' : Type 0) → A' → A') [ zero ↦ λ A' x. x | suc m ↦ λ A' x. x ]) A"
        "λ n. elim n as (λ x. ℕ → (A : Type 0) → A → A) [ zero ↦ λ m A x. x | suc k ↦ λ m A x. x ]"
        "λ {A} a. (record {F = λ X. X; map = λ {X} {Y} f x. f x}, zero)"
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("(i : 𝕀) → ℕ [ ]", "λ i. zero", false),
        ("(i : 𝕀) → ℕ [ i = 0 ↦ zero ]", "λ i. zero", false),
        ("(n : ℕ) × Le zero n", "(zero, z)", false),
        ("(n : ℕ) → ⊥ → Le n zero", "λ n b. absurd b", true),
        ("Acc zero", "acc (λ y l. elim l [ ])", true),
        ("At base", "at", false),
        ("Both", "record { one = z; two = λ i. zero }", true),
        ("Dec ℕ", "yes zero", false),
        ("Id S¹ base base", "refl", false),
        ("Id ℕ zero zero", "refl", true),
        ("Le zero zero", "z", true),
        ("Path (List (List S¹)) nil nil", "λ i. nil", false),
        ("Path (List S¹) nil nil", "λ i. nil", false),
        ("Path (List ℕ) nil nil", "λ i. nil", true),
        ("Path (Type 0) ℕ ℕ", "λ i. ℕ", false),
        ("Path Book page page", "λ i. page", true),
        ("Path Cone tip tip", "λ i. tip", false),
        ("Path Fan end end", "λ i. end", false),
        ("Path Free free free", "λ i. free", false),
        ("Path Set (of base) (of base)", "λ i. of (loop i)", true),
        ("Path S¹ base base", "λ i. loop i", false),
        ("Set", "of base", false),
        ("Steps zero zero", "here", false),
        ("Vec Unit (suc zero)", "more tt none", true),
        ("Vec ℕ (suc zero)", "more zero none", false),
        ("ℕ", "zero", false),
        ("∥ ℕ ∥₁", "∣ zero ∣₁", true),
        (p.errors.iter().map(|e| e.message.finding())).collect::<Vec<String>>()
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
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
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
        // (a `let` that is closed is forgotten: the next one stands at its place among the names)
        // (a `∧` with a side that does not hold, under a `∨` whose other side does not hold either: the next face is the one)
        // (a `∨` under a `∧`)
        // (a constructor of two fields, each in its place)
        // (a constructor's later field, whose type is an earlier field)
        // (a dimension that is set only through another; through two others; by a face around)
        // (a face that is a disjunction, at which the kernel keeps a system)
        // (a field of a `let`, and of a composition, which is written in one)
        // (a field of a field; a field of a value that a definition gives)
        // (a field of what a coercion gives)
        // (a field's value is read where the literal stands, not where the field is asked for; the value is a `let` of the term; or a `let` that is projected from)
        // (a later binder's type names an earlier variable of the signature)
        // (a later field's type names an earlier field, which is that field of the same value: of a record, and of a pair)
        // (a path that a `let` binds to a λ; one that a function gives; a square, whose first dimension alone decides)
        // (a path that a function by clauses gives: at a constructor, and at a variable, where the eliminator is stuck and its motive tells the ends)
        // (a path that is a definition with no body to see)
        // (a path that is a field of a variable; one that a coercion gives; one that a composition gives)
        // (a path that is a variable, from either end)
        // (a path that is moved into a subtype)
        // (a path whose type is a subtype)
        // (a subtype's face likewise. It stands in the type of `t`, which is pasted as a signature)
        // (a type that a `let` binds; one that is a `let`; an earlier field's value that is one)
        // (a type that a function by clauses computes, at the first constructor)
        // (a type that is a field of a known value: of a record's, of a tuple's)
        // (a V type along the line, from either end)
        // (An equation is forgotten after its face. The second face sets `j` by a disjunction, of which nothing is noted, so its literal stays plain; with `i = j` still held, `j` would
        // (an equation of a face around outlasts the faces further in: the second of two is served like the first)
        // (an inner `let` of the same name hides the outer one)
        // (and an `hcom`'s cap)
        // (as a parameter of the line's record)
        // (at the second constructor, where a wrong case would show a brace; through a variable that a `let` binds; a field after two recursive ones, each with its hypothesis)
        // (in a type: the ends of a path type, and a face of an extension type's system, are held against the type that is written before them)
        // (of an indexed family: the motive takes the index and then the scrutinee)
        // (of the second type of a `mutual` block: each type has a motive of its own)
        // (the `let`'s body is read by the field's telescope, so the print has `{A}` there)
        // (the cap and the tubes of a composition that stays, at a higher inductive type, are held against its type, which the kernel's term states; so are
        // (the case of a constructor with a recursive field binds a hypothesis too)
        // (the ends of a path type over a line of types)
        // (the equation stands in a face around, and the end in one further in)
        // (the same through a shorthand, which is handed the path and the dimension as variables)
        // (the second field; the second face of a kept system, where the first does not hold)
        // (Two records with one field's name, so that a wrong head shows a brace which antt refuses. A face's equations are forgotten after it: the second face sets `j` to 0,
        // (under a conjunction; with the end written first; at the other end; in a record's two parameters, each in its place)
        // (What a `coe` moves is held against its line's body, and a `let`'s body against what the `let` is. Each stands in the type of `t`, which is pasted as a
        // (what stands at a face is held against the type at that face)
        // count as 0, and the literal as the other record's.)
        // signature.)
        // the two parts of a `vin`, against the two types that it carries)
        // through `i = j`, where the first had it at 1. And a coercion's path has the ends of its line's END.)
        ["suc (suc zero)", "suc (suc (suc (suc zero)))"]
        abbrev C : Type 0\nC = S¹\n\n\
        antt_terms::with_large_stack(move |stack| {
        assert!(
        assert!(c.decls.iter().all(|d| d.status == Status::Admitted));
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(nf.contains(case), "{name}: {nf}");
        assert!(nf.contains(holds), "{nf}");
        assert_eq!(
        c.decls[0].errors[0].kind.clone()
        c.stopped.is_none() && c.decls.iter().all(|d| d.status == Status::Admitted)
        c.ty("t").expect("admitted")
        crate::elab::error::ElabErrorKind::ExpectedFunctionType
        data Acc : ℕ → Type 0 where\n  acc : {x : ℕ} → ((y : ℕ) → Le (suc y) x → Acc y) → Acc x\n\n\
        data At : S¹ → Type 0 where\n  at : At base\n\n\
        data Book : Type 0 where\n  page : Book\n  spine : (C → Book) → Book\n  leaf : (f : C → Book) (p : C) (i : 𝕀) → Book [ i = 0 ↦ spine f | i = 1 ↦ f p ]\n\n\
        data Cone : Type 0 where\n  tip : Cone\n  ray : (p : S¹) (f : S¹ → Cone) (i : 𝕀) → Cone [ i = 0 ↦ f p | i = 1 ↦ f p ]\n\n\
        data Fan : Type 0 where\n  mid : (Ray → Fan) → Fan\n  end : Fan\n  rib : (p : Ray) (f : Ray → Fan) (i : 𝕀) → Fan [ i = 0 ↦ mid f | i = 1 ↦ f p ]\n\n\
        data Free : Type 0 where\n  free : Free\n  idle : (None → Free) → Free\n  never : (p : None) (f : None → Free) (i : 𝕀) → Free [ i = 0 ↦ idle f | i = 1 ↦ f p ]\n\n\
        data Le : ℕ → ℕ → Type 0 where\n  z : {n : ℕ} → Le zero n\n  s : {m n : ℕ} → Le m n → Le (suc m) (suc n)\n\n\
        data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\n\
        data Ray : Type 0 where\n  from : Ray\n  to : (i : 𝕀) → Ray [ i = 0 ↦ from ]\n\n\
        data Set : Type 0 where\n  of : S¹ → Set\n  hub : (S¹ → Set) → Set\n  spoke : (p : S¹) (f : S¹ → Set) (i : 𝕀) → Set [ i = 0 ↦ hub f | i = 1 ↦ f p ]\n\n\
        data Steps : ℕ → ℕ → Type 0 where\n  here : {n : ℕ} → Steps n n\n  on : {m n : ℕ} → Steps m n → Steps m (suc n)\n\n\
        data S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\n\
        data Vec (A : Type 0) : ℕ → Type 0 where\n  none : Vec A zero\n  more : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\n\
        for (ty, value, stays) in cases {
        format!(
        format!(
        format!("abbrev v : {behind} [ i = 1 ] → ℕ\nv i j φ a b = [ φ ↦ [ ] ]\n"),
        format!("λ (i : 𝕀) (j : 𝕀). λ {{A}} {{B}}. [ i = 0 ↦ {inner} | i = 1 ↦ {inner} ]")
        let c = check_file(&open, antt_terms::StackBudget::UNLIMITED);
        let c = check_file(&stuck, antt_terms::StackBudget::UNLIMITED);
        let c = check_file(&text, antt_terms::StackBudget::UNLIMITED);
        let c = check_file(&whole, antt_terms::StackBudget::UNLIMITED);
        let c = check_file(plain, antt_terms::StackBudget::UNLIMITED);
        let nf = read_back(&format!("{RECORDS}{t}"), "", "t");
        let nf = read_back(&whole, "", "t");
        let nf = read_back(text, "", name);
        let nf = |name: &&str| c.normal_form(name).expect("within the limits");
        let p = c.decls.iter().find(|d| d.name == "p").expect("p");
        let text = format!("data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n{whole}");
        let ty = antt_terms::with_large_stack(move |stack| {
        let whole = format!("{RECORDS}{t}");
        mutual\n  data Ring : Type 0 where\n    on : Ring\n    round : (i : 𝕀) → Ring [ i = 0 ↦ on | i = 1 ↦ on ]\n  data None : Type 0 where\n\n\
        names.iter().map(nf).collect()
        nf.starts_with("λ n x") && nf.ends_with("[ d m ↦ d n ]"),
        normal_forms(text, &["two", "four"]),
        read_back(&applied, "", "t"),
        read_back(&text, "", "v");
        read_back(f, "", "f"),
        read_back(text, "", "dead"),
        read_back(text, "", "famOf"),
        read_back(text, "", "g"),
        read_back(text, "", "g2"),
        read_back(text, "", "g3"),
        read_back(text, "", "given"),
        read_back(text, "", "idFam"),
        read_back(text, "", "lift"),
        read_back(text, "", "one"),
        read_back(text, "", "short"),
        read_back(text, "", "two"),
        read_back(text, "", "under"),
        record Both : Type 0 where\n  one : Le zero zero\n  two : Path ℕ zero zero\n\n";
        refused_as,
        said.iter().any(|m| m.contains("a tuple is checked against")
        }
        })
        });
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // (a variable that the normal form binds; the literal's `f` is renamed `f'` to stay clear of it)
    // the declaration of `t`, and what its printed type or its normal form holds
    // what is declared after `Fam` and `idFam`; `t`'s `unfolding` line; the normal form of `t`, with `#` for the literal
    ] {
    ] {
    ] {
    ] {
    ];
    ];
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(admitted);
    assert!(nf.contains("[ i = 0 ∨ i = 1 ↦ [ 0 = 0 ↦ "), "{nf}");
    assert!(nf.ends_with("[ box ⦃n = n⦄ m ↦ box ⦃n = m⦄ n ]"), "{nf}");
    assert!(ty.contains(parts), "{ty}");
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
    assert_eq!(ask(pasted, "again").0, nf);
    assert_eq!(normal_forms(text, &["three"]), ["suc (suc (suc zero))"]);
    assert_eq!(read_back(inside, "", "inside"), "λ {A} f. f (λ x. x)");
    assert_eq!(read_back(k, "", "k"), "λ {A} x {B} y. x");
    assert_eq!(read_back(k, "", "k"), "λ {A} ⦃o = x⦄ y. x");
    assert_eq!(read_back(lev, " {ℓ}", "lev"), "λ {A} x. x");
    assert_eq!(read_back(more, "", "more"), "λ {A} x. x");
    assert_eq!(read_back(text, "", "alg"), "record {op = λ {X} f x. f x}");
    assert_eq!(read_back(text, "", "clash"), "λ {T = T'} x. T");
    assert_eq!(read_back(text, "", "dashed"), "λ { -x- } y. y");
    assert_eq!(read_back(text, "", "pick"), "λ {A} a {B} b. a");
    assert_eq!(read_back(text, "", "renamed"), "λ {A = B} x. x");
    assert_eq!(read_back(text, "", "t"), "λ c. λ (i : 𝕀). λ u. zero");
    assert_eq!(read_back(text, "", "via"), "held.map {X = ℕ} {Y = ℕ}");
    assert_eq!(read_back(two, "", "two"), "λ {A} {B} a b. a");
    const EXPLICIT: &str = "record {h = λ A a. a}";
    const FAM: &str = "record Fam : Type 1 where\n  pub F : Type 0 → Type 0\n  \
    const IMPLICIT: &str = "record {g = λ {A} a. a}";
    const LITERAL: &str = "record {F = λ X. X; map = λ {X} {Y} f x. f x}";
    const RECORDS: &str = "record Rc : Type 1 where\n  g : {A : Type 0} → A → A\n\nrecord Rd : Type 1 where\n  h : (A : Type 0) → A → A\n\n\
    const RECORDS: &str = "record Rc : Type 1 where\n  g : {A : Type 0} → A → A\n\nrecord Rd : Type 1 where\n  h : (A : Type 0) → A → A\n\n\
    for (declared, unfolding, printed) in cases {
    for (t, holds) in [
    for (t, holds) in [
    for (text, name, case) in [
    for text in [
    let (nf, ty) = ask(text.clone(), name);
    let (stuck, open) = (text(""), text("unfolding inner\n"));
    let above = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
    let admitted = antt_terms::with_large_stack(move |_| {
    let applied = format!("{FAM}abbrev t : (Fam → ℕ) → ℕ\nt f = f idFam\n");
    let ask = |text: String, name: &'static str| {
    let behind = "(i j : 𝕀) (φ : 𝔽) (a b : ℕ) → [ φ ] → [ i = 0 ] → {_ : Unit {0}} →";
    let boxed = "data Box : Type 0 where\n  box : ⦃n : ℕ⦄ → ℕ → Box\n\n\
    let cases = [
    let cases = [
    let f = "abbrev f : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → ℕ → {A : Type 0} → (A → A) → A → A\n\
    let inner = "[ j = 0 ↦ λ x y. x | j = 1 ↦ λ x y. x ]";
    let inside = "abbrev inside : {A : Type 0} → ((A → A) → A) → A\ninside f = f (λ x. x)\n";
    let k = "abbrev k : {A : Type 0} (x : A) {B : Type 0} → B → A\nk x y = x\n";
    let k = "abbrev k : {A : Type 0} ⦃o : A⦄ → A → A\nk ⦃o = x⦄ y = x\n";
    let lev = "abbrev lev {ℓ} : {A : Type ℓ} → A → A\nlev x = x\n";
    let more = "abbrev Fun : Type 0 → Type 0\nFun A = A → A\n\n\
    let nf = read_back(boxed, "", "swap");
    let nf = read_back(text, "", "f");
    let nf = read_back(text, "", "v");
    let parts = "vin i record {g = λ {A} a. a} record {h = λ A a. a}";
    let pasted = format!("{text}\nabbrev again{levels} : {ty}\n{unfolding}again = {nf}\n");
    let plain = "abbrev k : {A : Type 0} (x : A) {B : Type 0} → B → A\nk = λ A x B y. x\n";
    let refused_as = antt_terms::with_large_stack(move |_| {
    let said = antt_terms::with_large_stack(move |_| {
    let text =
    let text = "abbrev dashed : { -x- : Type 0 } → -x- → -x-\ndashed y = y\n";
    let text = "abbrev h : (n : ℕ) (A : Type 0) → A → A\n\
    let text = "abbrev one : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → {A : Type 0} → A → A\none i x = x\n\n\
    let text = "abbrev under : (i : 𝕀) (φ : 𝔽) → [ φ ] → {A : Type 0} → A → A\nunder i φ x = x\n";
    let text = "abbrev v : (i k : 𝕀) (φ : 𝔽) (a : ℕ) → [ i = 0 ∨ i = 1 ] → [ i = k ] → [ φ ] → {_ : Unit {0}} → ℕ\nv i k φ a = a\n";
    let text = "data T : Type 0 where\n  t : T\n\nabbrev T2 : Type 0\nT2 = T\n\n\
    let text = "double : ℕ → ℕ\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n\n\
    let text = "record Fam : Type 1 where\n  pub F : Type 0 → Type 0\n  \
    let text = "record Fam : Type 1 where\n  pub F : Type 0 → Type 0\n  \
    let text = "record Fam : Type 1 where\n  pub F : Type 0 → Type 0\n  \
    let text = "record Rc : Type 1 where\n  g : {A : Type 0} → A → A\n\nrecord Rd : Type 1 where\n  h : (A : Type 0) → A → A\n\n\
    let text = "record U : Type 0 where\n\ndata D : Type 0 where\n  d : {_ : U} → ℕ → D\n\n\
    let text = "two : ℕ\ntwo = suc (suc zero)\n\nabbrev three : ℕ\nthree = suc two\n";
    let text = format!("data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n{text}");
    let text = format!("data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n{text}");
    let text = |line: &str| {
    let two = "abbrev two : {A B : Type 0} → A → B → A\ntwo a b = a\n";
    let ty = antt_terms::with_large_stack(move |_| {
    let whole = format!("data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n{text}");
    nf
    read_back_unfolding(text, levels, "", name)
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `antt nf` says what a definition computes to, with EVERYTHING unfolded: abstract definitions too, whoever may unfold them in
//! a proof (spec §4.14, "What is shown"). And what it prints is read back as a body at the definition's own signature.
/// [`read_back`], where `again` has the line `unfolding` after its signature (empty, or a whole line with its line end).
/// `antt nf` unfolds everything, so it sees through an abstract definition too: that print is read under
/// `g`'s normal form has no λ at `{A}`: it is stuck on `n` there. antt binds `A` all the same, and would hold the `elim` against `A → A`. So the
/// `held` has a hole, so it has no body and is its own normal form. Its declared type tells which record it is of, so the implicit arguments
/// `{-` opens a comment and `-}` closes one, so a space keeps each brace from such a name.
/// A body goes by its signature: at an implicit position antt binds a variable itself, unless the text has `{x}` there (spec §4.11, "implicit
/// A definition in a `mod _` block takes the block's parameters first, each as the block declares it, and `antt type` prints them so.
/// A dimension, a cofibration and a face's proof each take a position of the telescope, and the proof is not written.
/// A hypothesis that is printed in front of a system reads otherwise in each of its faces, so it is printed as `0 = 0`.
/// A subtype or a `{_ : A}` between two faces is not written, and the outer face is.
/// A type that is wanted in head form and is stuck on an abstract definition: the refusal names that definition, though the
/// A type's head is computed as the kernel computes it: a `let`, a variable that a `let` of the term binds, a V type at an end of its
/// A λ of the normal form binds a variable whose type the declared type shows. So that variable tells which record it is of, and the implicit
/// A λ past the telescope's end has a plain binder, and so has one inside the body. A level parameter is no binder of the term.
/// against the rest of the type, so nothing is added.
/// An abstract definition's normal form is its value, and not its own name. `four` has no `unfolding` line, since its check
/// And what an `fcoe` moves is held against its line's body. Each normal form reads back ([`read_back`]).
/// antt reads the value of a record's field by the field's declared telescope, as it reads a body by its signature. The literal is found under the
/// arguments of a field that is projected from it are written by name. So too in a λ that is an argument of a definition's call (`Takes` has a
/// At an instance position the binder, and an argument, stand in `⦃ ⦄`.
/// by its own. The `vin` stands in the type of `t`, which [`read_back`] pastes as a signature.
/// declaration's text does not mention it (a computation came to it). With the name on the line the declaration is admitted.
/// dimension, a field of what comes to a literal, and a stuck path at an end, which is what its type's boundary has there. Of the two records one binds `A` implicitly and one explicitly, so a type taken at the
/// here because the body names the data type `T`, and one that its author named otherwise.
/// hole, so its call is stuck).
/// implicit field, and over a `mutual` block. ([`read_back`] holds that.) Each case binds all its constructor's fields, and then the index's equation.
/// In each of these places the value of a record literal's field binds the field's implicit positions in braces, and the normal form reads back.
/// needs none, and its value goes through `two` and `double`, which are abstract as well.
/// No text can bind or give what is declared `{_ : A}`, so a print leaves it out.
/// of a field that is projected from it are written by name.
/// parameters are `levels`, whose type is what `antt type` prints for `name`, and whose body is the normal form as it is printed. Nothing is
/// part is a function from the one type to the other: so the λ's variable tells its record, `r.g {A = A} a`, and the λ's body is a literal of the other record.
/// print binds it too, and applies the `elim` to it; `g2` has two such positions. `g3`'s is stuck at an explicit position: there antt binds nothing more and holds the rest
/// refused (holes are allowed), and the normal form of `again` is the same text.
/// So is an abbreviation's that mentions an abstract definition.
/// the definition's own `unfolding` line.
/// The equivalence of a V type is held against the prelude's type of equivalences, which no term states. Its first
/// The faces of a system are read by the signature as the body is, so a λ at an implicit position there has braces too.
/// the field's own type.
/// The name in the braces is the position's. A variable of another name is bound after the `=`: one that cannot be spelled like the position,
/// The normal form of `name` in `text`, after checking that it reads back: `text` is checked again with a definition `again` after it, whose level
/// The normal form of a function that matches at an index which is a constructor reads back: with a field that is the index, with a recursive field and its hypothesis, with an
/// The normal forms of `names` in `text`, which is admitted whole.
/// The two parts of a `vin` go by the two types that it carries. Of these two records one binds `A` implicitly and one explicitly, and each literal is written
/// Under a disjunction a normal form is a system. antt binds an implicit position in front of it, and reads no system that is applied.
/// Which types are propositions by their shape: a call at such a type stays, and a call at any other is computed.
/// wrong end finds no field of the implicit literal's, and the print is refused. Two more have one field's name, so that a wrong head shows a brace. Each literal stands in the type of `t` or in its normal form, and [`read_back`] pastes both.
/// λ-insertion"). So a λ of the normal form that stands at such a position is printed in braces. With plain binders the text is refused.
/// λs and in a tuple, where the declared type shows which record it is of, be it through a shorthand. A record's parameters are no positions of
fn a_blocks_parameters_are_bound_as_the_block_declares_them() {
fn a_brace_is_kept_from_a_name_that_begins_or_ends_with_a_dash() {
fn a_call_stays_where_its_type_is_a_proposition_by_its_shape() {
fn a_field_of_a_definition_with_no_body_takes_its_implicit_arguments_by_name() {
fn a_field_of_a_variable_that_a_normal_form_binds_takes_its_implicit_arguments_by_name() {
fn a_fields_value_binds_the_fields_implicit_positions_in_braces() {
fn a_hypothesis_that_is_lifted_out_of_a_system_reads_back() {
fn a_normal_form_binds_an_implicit_position_at_a_face_in_braces() {
fn a_normal_form_binds_an_implicit_position_in_braces() {
fn a_normal_form_has_the_brackets_of_each_position() {
fn a_normal_form_leaves_out_an_implicit_position_with_no_name() {
fn a_normal_form_with_no_lambda_at_an_implicit_position_is_expanded_there() {
fn a_normal_forms_other_binders_are_plain() {
fn a_record_literal_is_found_wherever_the_declared_types_tell_its_record() {
fn a_system_behind_what_is_not_written_reads_back() {
fn a_type_that_is_stuck_on_an_abstract_definition_is_told_so() {
fn a_types_head_is_computed_as_the_kernel_computes_it() {
fn a_v_types_equivalence_and_what_an_fcoe_moves_go_by_their_types() {
fn an_implicit_binder_of_another_name_is_bound_beside_the_positions() {
fn an_implicit_position_is_bound_in_front_of_a_system() {
fn normal_forms(text: &str, names: &'static [&'static str]) -> Vec<String> {
fn read_back(text: &str, levels: &str, name: &'static str) -> String {
fn read_back_unfolding(text: &str, levels: &str, unfolding: &str, name: &'static str) -> String {
fn the_normal_form_of_a_match_at_a_constructor_index_reads_back() {
fn the_normal_form_of_an_abbreviation_goes_through_what_is_abstract() {
fn the_normal_form_of_an_abstract_definition_is_its_value() {
fn the_positions_are_counted_through_every_sort_of_binder() {
fn the_two_parts_of_a_vin_go_by_its_two_types() {
use crate::session::{CheckOptions, Status, check_file, check_file_with};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
