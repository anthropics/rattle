




















































                            abbrev pub h : (g : T → T → T) → Sg g\nh g e P _ _ x = rw e x\n";
                            abbrev pub W : Type 0\nW = Wrap Tag\n\nabbrev pub mk : {A : Type 0} → Wrap A\nmk = w\n";
                     abbrev pub Al : Type 0\nAl = Tag\n\nabbrev pub W : Type 0\nW = Wrap Al\n\n\
                     abbrev pub mk : {A : Type 0} → Wrap A\nmk = w\n";
                     abbrev pub W : Type 0\nW = Wrap Al\n\nabbrev pub mk : {A : Type 0} → Wrap A\nmk = w\n",
                     abbrev pub W : Type 0\nW = Wrap Al\n\nabbrev pub mk : {A : Type 0} → Wrap A\nmk = w\n",
                     abbrev W : Type 0\nW = Wrap (v.mul (v.mul x x) x)\n\nabbrev mk : {e : E} → Wrap e\nmk = w\n";
                     infixl 7 ◌⊛◌\nopen v use mul as ◌⊛◌\n\ndata Wrap (e : E) : Type 0 where\n  w : Wrap e\n\n\
                     pub data Wrap (A : Type 0) : Type 0 where\n  w : Wrap A\n\nabbrev Al : Type 0\nAl = (x : Tag) → D x\n\n\
                     pub data Wrap (A : Type 0) : Type 0 where\n  w : Wrap A\n\nabbrev Al : Type 0\nAl = Tag\n\n\
                    "\nabbrev pub r : R\nr = record { f = zero; g = suc zero }\n",
                    "\nabbrev pub r : R\nr = record { f = zero; g = zero }\n",
                    "\nabbrev pub r : R\nr = record { f = zero; g = zero }\n",
                    "\nabbrev pub r : R\nr = record { f = zero; g = zero }\n",
                    "\nabbrev pub r : R\nr = record { f = zero; g = zero }\n",
                    "abbrev pub box : {A : Type 0} → A → Wrap A\nbox a = w\n\npub keep : (x : Tag) → D x\nkeep x = d x\n",
                    "abbrev pub Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\npub lem : Path ℕ zero zero\nlem = λ i. zero\n",
                    "abbrev pub Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\npub lem : Path ℕ zero zero\nlem = λ i. zero\n",
                    "from t.M use N, z, f, q\n\nabbrev pub pick : {m : N} → Id N (f m) (q z) → N\npick p = z\n\nabbrev pub uses : N\nuses = pick refl\n",
                    "from t.M use Tag, D, Wrap, box, keep\n\nabbrev pub k : Wrap ((t : Tag) → D t)\nk = search (box keep)\n",
                    "from t.M use Tag, Wrap, w\n\nabbrev pub W : Type 0\nW = Wrap Tag\n\nabbrev pub mk : {A : Type 0} → Wrap A\nmk = w\n",
                    "from t.M use Tag\nuse t.A as P\nuse t.B as Q\n\nabbrev pub k : Tag\nk = search (Q.t0)\n",
                    "from t.T use C, U\nfrom t.M U use a, b\n\npub k : ⦃c : C⦄ → U\nk ⦃c⦄ = c.it\n\npub n : U\nn = k\n",
                    "from t.T use C, u\nmod M (A : Type 0) where\n\ninstance pub a : C\na = record { it = u }\n\npub b : C\nb = a\n",
                    "infix 1 ◌!\n◌! : Type 0 → Type 0\nA ! = A\n\nfrom t.M (t.T.U → t.T.U) use s\n",
                    "infixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\nn + m = n\n\ninfixl 6 ◌*◌\nabbrev pub ◌*◌ : ℕ → ℕ → ℕ\nn * m = n\n",
                    "pub data Box (F : Tag → Type 0) : Type 0 where\n  b : Box F\n\nabbrev pub W : Type 0\nW = Box (λ x. D x)\n\nabbrev pub mk : {F : Tag → Type 0} → Box F\nmk = b\n",
                    "pub data Tag : Type 0 where\n  tag : Tag\n\npub data D : Tag → Type 0 where\n  d : (t : Tag) → D t\n\n\
                    "pub data Tag : Type 0 where\n  tag : Tag\n\npub data Gat : Type 0 where\n  gat : Gat\n\n\
                    "pub mod Kid\n\npub data Tag : Type 0 where\n  tag : Tag\n\npub data Wrap (A : Type 0) : Type 0 where\n  w : Wrap A\n",
                    "pub mod M\n\n",
                    "use t.M as dep\nuse package.dep.K\n\nabbrev pub k : dep.Tag\nk = search (dep.t0)\n",
                    "use t.M\n\nmod _ (B : Type 0) where\n  from M t.T.V use s\n  pub ruleset r = s\n\n  i : B → B\n  i x = x\n",
                    _ = std::fs::copy(entry.path(), to.join(entry.file_name())).expect("a copy")
                    abbrev pub mk : {e : E} → Wrap e\nmk = w\n";
                    AT_U,
                    NAT,
                    NAT,
                    NAT,
                    pub data Wrap (e : E) : Type 0 where\n  w : Wrap e\n\nabbrev pub W : Type 0\nW = Wrap (◌+◌ x (◌*◌ x x))\n\n\
                    REC,
                    REC,
                    REC,
                    REC,
                    REC,
                    WRAP,
                    WRAP,
                "-- (text to add) pub from incr.Base use two",
                "F",
                "F",
                "F",
                "F",
                "F/B",
                "F/C",
                "Far",
                "Far",
                "Far",
                "H",
                "H",
                "H",
                "H",
                "H",
                "H",
                "H",
                "H",
                "H",
                "H",
                "H",
                "H",
                "H",
                "H",
                "H",
                "H",
                "H",
                "H",
                "H",
                "H",
                "H",
                "H",
                "H",
                "H",
                "K",
                "K",
                "K/M/Sub",
                "M",
                "M",
                "M",
                "M",
                "M",
                "M",
                "M",
                "M",
                "M",
                "M",
                "M",
                "M",
                "M",
                "M",
                "M",
                "M",
                "M/Kid",
                "Mid",
                "Mid",
                "Mid",
                "mutual\n  pub data T : Type 0 where\n    f0 : T\n  pub data F : Type 0 where\n    t0 : F\n    f1 : F\n",
                "mutual\n  pub data T : Type 0 where\n    t0 : T\n    f0 : T\n  pub data F : Type 0 where\n    f1 : F\n",
                "mutual\n  pub data T : Type 0 where\n    t0 : T\n    f0 : T\n  pub data F : Type 0 where\n    f1 : F\n",
                "mutual\n  pub data T : Type 0 where\n    t0 : T\n    f0 : T\n  pub data F : Type 0 where\n    f1 : F\n",
                "pub from incr.Base use two",
                "R",
                "R",
                "R",
                "T",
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
                &["from t.F use ℕ, zero, ◌+◌\n\nabbrev pub k : ℕ\nk = zero + zero + zero\n"],
                &["from t.F.B use ℕ, zero\n\nabbrev pub three : ℕ\nthree = zero\n"],
                &["from t.K.M use lem\nfrom t.K use ℕ\n\npub ruleset S = lem\n"],
                &["from t.M use ", LAWS_USED, "\nuse t.Em as a", NOTED_HINTED],
                &["from t.M use ", LAWS_USED, "\nuse t.Em as a", NOTED_HINTED],
                &["from t.M use ", LAWS_USED, "\nuse t.Em as a", NOTED_HINTED],
                &["from t.M use T, F, t0 as c, f0 as c\n\nabbrev pub k : F\nk = c\n"],
                &["from t.M use T, F, t0 as c, f0 as c\n\nabbrev pub k : T\nk = c\n"],
                &["from t.M use t0 as c, f0 as c\n\npub data U : Type 0 where\n  u : U\n"],
                &["from t.M use ℕ, zero, R, r\n\nopen r use f, g\n\nabbrev pub x : ℕ\nx = f\n"],
                &["from t.M use ℕ, zero, R, r\n\nopen r use f, g\n\nabbrev pub x : ℕ\nx = g\n"],
                &["from t.M use ℕ, zero, ◌+◌, ◌*◌\n\nabbrev pub k : ℕ\nk = zero + zero * zero\n"],
                &["from t.M use ℕ, zero, ◌+◌\n\nabbrev pub k : ℕ\nk = zero + zero\n"],
                &["from t.M use ℕ, zero\n\nabbrev pub b : ℕ\nb = zero\n"],
                &["from t.M.Kid use W, mk\n\nabbrev pub k : W\nk = search (mk)\n"],
                &["from t.Mid use s\n\npub k : t.M.T {1}\nk = search s\n"],
                &["from t.Mid use ℕ, zero, f\n\nabbrev pub k : ℕ\nk = zero\n"],
                &["from t.Mid use ℕ, zero, lem\n\npub ruleset S = lem\n"],
                &["from t.Mid use ℕ, zero, R.f\n\nabbrev pub k : ℕ\nk = zero\n"],
                &["from t.Mid use ℕ, zero, ◌+◌\n\nabbrev pub k : ℕ\nk = zero + zero\n"],
                &["from t.Mid use ℕ, zero\nuse t.Mid.MM\n\nabbrev pub k : ℕ\nk = zero\n"],
                &["mod B\nfrom t.F.B use *\n\nabbrev pub thm : Id ℕ zero zero\nthm = refl\n"],
                &["mod B\nfrom t.F.B use *\n\nabbrev pub thm : Id\nthm = it\n"],
                &["mod B\nmod C\npub from t.F.B use *\npub from t.F.C use *\n"],
                &["mod B\npub from t.M use one\npub from t.F.B use *\n"],
                &["mod Mid (B : Type 0) where\npub from t.M (B → B) use s\n"],
                &["pub data N : Type 0 where\n  z : N\n  s : N → N\n\n", FQ],
                &["pub data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev pub one : ℕ\none = zero\n"],
                &["pub from t.M use t0 as c, f0 as c\n\npub data U : Type 0 where\n  u : U\n"],
                &["pub from t.M use ℕ, zero, suc, ◌+◌, R, R.◌⊕◌\n", N],
                &["pub k : t.T.U → t.M.S t.T.U\nk x = search t.Mid.r\n"],
                &["unfoldable from t.M use a\nfrom t.M use ℕ, zero\n", N],
                &["use t.F\n\npub thm : Id F.ℕ F.two (F.suc F.one)\nunfolding F.two\nthm = refl\n"],
                &["use t.F\nuse t.M\n\nabbrev pub k : M.ℕ\nk = F.one\n"],
                &["use t.M as Q\nfrom t.K use W\n\nabbrev pub k : (Q : W) → W\nk Q = Q\n"],
                &[NAT, "infixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\nn + m = n\n"],
                &[NAT, "pub data C : Type 0 where\n  red : C\n  blue : C\n"],
                &[TYPES, "\npub record C : Type 0 where\n  pub it : U\n"],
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
                ],
                ],
                false => {
                true => copy(&entry.path(), &to.join(entry.file_name())),
                }
            "    → P a (g b z) → P (g a z) (g b z)\nk B g z e P x = rw e x\n",
            "A",
            "F",
            "F",
            "F/B",
            "F/B",
            "F/B",
            "F/B",
            "F/B",
            "F/B",
            "F/C",
            "H",
            "K",
            "M",
            "M",
            "M",
            "M",
            "M",
            "M",
            "M",
            "M",
            "M",
            "M",
            "M",
            "M",
            "M",
            "M",
            "M",
            "M",
            "M",
            "M",
            "Mid",
            "Mid",
            "Mid",
            "R",
            "Ty",
            "Ty",
            "use t.F as a\n\nabbrev pub k : (B : Type 0) (g : B → B → B) (z : B) (e : (n : B) → Path B (g n z) n) (P : B → B → Type 0) {a b : B}\n",
            &[
            &[
            &[
            &[
            &["  pub f : ℕ\n  pub g : ℕ\n"],
            &["  pub f : ℕ\n  pub g : ℕ\n\nabbrev pub r : R\nr = record { f = zero; g = zero }\n"],
            &["  pub g : ℕ\n  pub f : ℕ\n"],
            &["  pub g : ℕ\n"],
            &["  pub g : ℕ\n\nabbrev pub f : Type 1\nf = Type 0\n"],
            &["  pub g : ℕ\n\nabbrev pub r : R\nr = record { g = zero }\n"],
            &["\n\nabbrev pub a : T\na = naught\n\nabbrev pub h :"],
            &["\n\nabbrev pub h :"],
            &["A : Type 1 where\n  pub S : Type 0\n"],
            &["A : Type 1 where\n  pub z : Type 0\n"],
            &["A : Type 1 where\n"],
            &["A : Type 1 where\n"],
            &["abbrev Al : Type 0\n"],
            &["abbrev nil : ℕ\nnil = zero\n\nabbrev pub one : ℕ"],
            &["abbrev pub Al : Type 0\n"],
            &["abbrev pub b : ℕ\nb = zero\n"],
            &["abbrev pub b : ℕ\nb = zero\n\nabbrev pub a : ℕ\na = zero\n"],
            &["abbrev pub nil : ℕ\nnil = zero\n\nabbrev pub one : ℕ"],
            &["abbrev pub one : ℕ → ℕ\none n = suc n\n"],
            &["abbrev pub one : ℕ"],
            &["abbrev pub one : ℕ"],
            &["abbrev pub one : ℕ"],
            &["abbrev pub one : ℕ\none = suc zero\n"],
            &["abbrev pub one : ℕ\none = suc zero\n\nunfoldable pub two : ℕ\ntwo = suc one\n"],
            &["abbrev pub one : ℕ\none = suc zero\n\nunfoldable pub two : ℕ\ntwo = suc one\n"],
            &["abbrev pub one : ℕ\none = zero\n"],
            &["abbrev pub three : ℕ\nthree = zero\n"],
            &["abbrev pub uno : ℕ\nuno = suc zero\n\nunfoldable pub two : ℕ\ntwo = suc uno\n"],
            &["Al = (x : Tag) → D x\n"],
            &["Al = (y : Tag) → D y\n"],
            &["data Tag : Type 0 where\n"],
            &["mod _ (B : Type 0) where\n  from M t.T.V use s\n"],
            &["mod _ where\n\nfrom M t.T.V use s\n\nmod _ (B : Type 0) where\n"],
            &["pub data Id : Type 0 where\n  it : Id\n\nabbrev pub one : ℕ"],
            &["pub data R : Type 0 where\n  f : R\n"],
            &["pub data Tag : Type 0 where\n"],
            &["pub data U : Type 0 where\n  any : U\n\npub mk"],
            &["pub data U"],
            &["pub data V : Type 0 where\n  any : V\npub tagf"],
            &["pub data ℕ : Type 0 where"],
            &["pub from dep.K use y0\n\npub data U"],
            &["pub from t.F.B use *\n"],
            &["pub from t.F.B use *\n\nabbrev pub one : ℕ → ℕ\none n = n\n"],
            &["pub from t.M use Tag"],
            &["pub from t.M use Tag, t0"],
            &["pub from t.M use ℕ, zero, lem"],
            &["pub from t.M use ℕ, zero\nfrom t.M use lem"],
            &["pub from t.M.Kid use W, mk, Tag as T2\n"],
            &["pub from t.M.Kid use W, mk, Tag as T2\n"],
            &["pub from t.M.Kid use W, mk\n"],
            &["pub from t.M.Kid use W, mk\n"],
            &["pub keep : (x : Tag) → D x\n"],
            &["pub keep : (y : Tag) → D y\n"],
            &["pub mk"],
            &["pub record R (A : Type 0) : Type 0 where"],
            &["pub record R : Type 0 where"],
            &["pub record R : Type 0 where\n  pub f : ℕ\n  pub g : ℕ\n"],
            &["pub record R : Type 0 where\n  pub f : ℕ\n  pub g : ℕ\n"],
            &["pub tagf"],
            &["pub use t.M as A"],
            &["pub use t.M as A\npub from t.M use N\npub use t.U as N"],
            &["pub use t.X as f\n\npub data ℕ : Type 0 where"],
            &[],
            &[],
            &[MUT],
            &[MUT],
            &[MUT],
            &[MUT],
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            ("@dep/K", &[YS]),
            ("@dep/K", &[YS]),
            ("@dep/K", &[YS]),
            ("@dep/K", &[YS]),
            ("@dep/K", &[YS]),
            ("@dep/K", &[YS]),
            ("@dep/K", &[YS]),
            ("@dep/K", &[YS]),
            ("@dep/Lib", &["pub mod K\n"]),
            ("@dep/Lib", &["pub mod K\n"]),
            ("@dep/Lib", &["pub mod K\n"]),
            ("@dep/Lib", &["pub mod K\n"]),
            ("@dep/Lib", &["pub mod K\n"]),
            ("@dep/Lib", &["pub mod K\n"]),
            ("@dep/Lib", &["pub mod K\n"]),
            ("@dep/Lib", &["pub mod K\n"]),
            ("A", &[AB]),
            ("B", &[AB]),
            ("Em", &["pub ", SHUT]),
            ("Em", &[SHUT]),
            ("Em", &[SHUT]),
            ("Em", &[SHUT]),
            ("Em", &[SHUT]),
            ("Em", &[SHUT]),
            ("Em", &[SHUT]),
            ("Em", &[SHUT]),
            ("Em", &[SHUT]),
            ("F", &["mod B\nunfoldable pub from t.F.B use *\n"]),
            ("F", &["mod B\nuse t.R\nfrom t.F.B use *\n"]),
            ("F", &[GLOB]),
            ("F", &[GLOB]),
            ("F", &[GLOB]),
            ("F", &[GLOB]),
            ("F", &[PAIRS]),
            ("F", &[PAIRS]),
            ("F", &[PAIRS]),
            ("F", &[PAIRS]),
            ("F", &[PAIRS]),
            ("F/B", &["pub data Id : Type 0 where\n  it : Id\n\n", KID]),
            ("F/B", &["pub from t.R use R\n"]),
            ("F/B", &["use t.M\n\n", KID]),
            ("F/B", &[KID]),
            ("F/B", &[KID]),
            ("F/B", &[KID]),
            ("F/B", &[KID]),
            ("F/B", &[NAT, "abbrev pub one : ℕ\none = suc zero\n"]),
            ("F/B", &[OPS]),
            ("Far", &["from t.Mid t.T.U use s\n", AT_U]),
            ("Far", &["from t.Mid {1} use O.v\n", AT_ONE]),
            ("Far", &["from t.Mid {1} use v\n", AT_ONE]),
            ("Far", &["from t.Mid {1} use v\n", AT_ONE]),
            ("Far", &["pub k : t.T.U → t.M.S t.T.U\nk = t.Mid.s\n"]),
            ("G", &["from t.H use U\n\nabbrev pub g : Type 0\ng = U\n"]),
            ("H", &["from t.M (t.T.U → t.T.U) use s\n", AT_U]),
            ("H", &["from t.M use ", LAWS_USED, ", z\n", NOTED]),
            ("H", &["from t.M use ", LAWS_USED, "\n", NOTED]),
            ("H", &["from t.M use ", LAWS_USED, "\n", NOTED]),
            ("H", &["from t.M use ", LAWS_USED, "\n", NOTED]),
            ("H", &["from t.M use ", LAWS_USED, "\n", NOTED_DEP]),
            ("H", &["from t.M use ", LAWS_USED, "\n", NOTED_DEP]),
            ("H", &["from t.M use ", LAWS_USED, "\n", NOTED_HINTED]),
            ("H", &["from t.M use ", LAWS_USED, "\n", NOTED_IMPLICIT]),
            ("H", &["from t.M use ", LAWS_USED, "\nuse t.M as Q", NOTED]),
            ("H", &["from t.M use E, x, ◌+◌, ◌*◌, W, mk\n", FINDS_A_TREE]),
            ("H", &["from t.M use E, x, ◌+◌, ◌*◌, W, mk\n", FINDS_A_TREE]),
            ("H", &["from t.M use N, ", LAWS_USED, "\n", NOTED]),
            ("H", &["from t.M use N\n\nabbrev pub k : Type 0\nk = N\n"]),
            ("H", &["from t.M use W, mk\n", FINDS]),
            ("H", &["from t.M use W, mk\n", FINDS]),
            ("H", &["from t.M use ℕ, zero, a\n", N]),
            ("H", &["from t.M use ℕ, zero, a\n", N]),
            ("H", &["from t.M use ℕ, zero, a\nfrom t.K use b as c\n", N]),
            ("H", &["from t.M use ℕ, zero, R, r\n\nopen r use f\n", N]),
            ("H", &["from t.M use ℕ, zero, R, r\n\nopen r use f\n", N]),
            ("H", &["from t.M use ℕ, zero, R, r\n\nopen r use f\n", N]),
            ("H", &["from t.M use ℕ, zero, R.f as h\n", N]),
            ("H", &["from t.M use ℕ, zero, R.f\n", N]),
            ("H", &["from t.M use ℕ, zero, R.◌⊕◌\n", N]),
            ("H", &["from t.M use ℕ, zero, red\n", N]),
            ("H", &["from t.M use ℕ, zero, ◌+◌, R, R.◌⊕◌\n", USES]),
            ("H", &["from t.M use ℕ, zero, ◌+◌\n", N]),
            ("H", &["from t.Mid use ", LAWS_USED, "\n", NOTED]),
            ("H", &["from t.Mid use ", LAWS_USED, "\n", NOTED_DEP]),
            ("H", &["from t.Mid use MM.ℕ, MM.zero, MM.R.f\n", N]),
            ("H", &["from t.Mid use ℕ, zero, suc, ◌+◌, R, ◌⊕◌\n", THM]),
            ("H", &["from t.Mid use ℕ, zero, ◌+◌, R, ◌⊕◌\n", USES]),
            ("H", &["mod B\nfrom t.H.B use *\n", NOTED_HINTED]),
            ("H", &["mod B\nfrom t.H.B use *\n", NOTED_HINTED]),
            ("H", &["mod Sub\nfrom t.M use ℕ, zero, ◌+◌, R, R.◌⊕◌\n", N]),
            ("H", &["use t.F\nfrom t.M use ", LAWS_USED, "\n", NOTED]),
            ("H", &["use t.F\nfrom t.M use ", LAWS_USED, "\n", NOTED]),
            ("H", &[HD]),
            ("H", &[HD]),
            ("H", &[HD]),
            ("H", &[HD]),
            ("H", &[LEAVES_A_BLANK]),
            ("H", &[PRINTS_NOTHING]),
            ("H", &[PRINTS_NOTHING]),
            ("H", &[PRINTS_NOTHING]),
            ("H", &[SH]),
            ("H", &[SH]),
            ("H", &[SH_THROUGH]),
            ("H", &[SH_THROUGH]),
            ("H", &[SH_THROUGH]),
            ("H/B", &[LAWS, "\nabbrev pub a : T\na = z\n"]),
            ("H/B", &[LAWS]),
            ("H/Sub", &["from t.H use ℕ, zero, ◌+◌, R, ◌⊕◌\n", USES]),
            ("K", &["pub data W : Type 0 where\n  w : W\n"]),
            ("K/M", &["pub mod Sub\nfrom t.K use ℕ, zero, lem\n", N]),
            ("M", &["data U : Type 0 where\n  u : U\n"]),
            ("M", &["from dep.K use Y\n\n", LAWS]),
            ("M", &["mod Kid\npub from t.M.Kid use W, mk, Tag as T2\n"]),
            ("M", &["mod Kid\npub from t.M.Kid use W, mk, Tag as T2\n"]),
            ("M", &["mod Kid\npub from t.M.Kid use W, mk\n"]),
            ("M", &[BY_CASES, "\ndata U : Type 0 where\n  any : U\n"]),
            ("M", &[KID]),
            ("M", &[LAWS]),
            ("M", &[LAWS]),
            ("M", &[LAWS]),
            ("M", &[LAWS]),
            ("M", &[LAWS]),
            ("M", &[LAWS]),
            ("M", &[LAWS]),
            ("M", &[LAWS]),
            ("M", &[LAWS]),
            ("M", &[LAWS]),
            ("M", &[LAWS]),
            ("M", &[LAWS]),
            ("M", &[LAWS]),
            ("M", &[LAWS]),
            ("M", &[LAWS]),
            ("M", &[LAWS]),
            ("M", &[LAWS]),
            ("M", &[LAWS]),
            ("M", &[LAWS]),
            ("M", &[LEVELED]),
            ("M", &[LEVELED]),
            ("M", &[LEVELED]),
            ("M", &[LEVELED]),
            ("M", &[MUT]),
            ("M", &[MUT]),
            ("M", &[MUT]),
            ("M", &[MUT]),
            ("M", &[NAT, "abbrev pub a : ℕ\na = zero\n"]),
            ("M", &[NAT, "abbrev pub a : ℕ\na = zero\n"]),
            ("M", &[NAT, "abbrev pub a : ℕ\na = zero\n"]),
            ("M", &[NAT, "unfoldable pub a : ℕ\na = zero\n"]),
            ("M", &[NAT]),
            ("M", &[OPS]),
            ("M", &[OPS]),
            ("M", &[OVER_A_TYPE]),
            ("M", &[OVER_A_TYPE]),
            ("M", &[OVER_A_TYPE]),
            ("M", &[OVER_A_TYPE]),
            ("M", &[OVER_A_TYPE]),
            ("M", &[REC1, MAKES]),
            ("M", &[REC]),
            ("M", &[REC]),
            ("M", &[REC]),
            ("M", &[REC]),
            ("M", &[REC]),
            ("M", &[RECOP]),
            ("M", &[ROP2]),
            ("M", &[ROP]),
            ("M", &[ROP]),
            ("M", &[ROP]),
            ("M", &[TAGS]),
            ("M", &[TAGS]),
            ("M", &[TAGS]),
            ("M", &[TAGS]),
            ("M", &[TAGS]),
            ("M", &[TAGS]),
            ("M", &[TREE]),
            ("M", &[TREE]),
            ("M", &[US]),
            ("M", &[WRAP, BINDS]),
            ("M/Kid", &[OUT_OF_REACH]),
            ("M/Kid", &[OUT_OF_REACH]),
            ("M/Kid", &[OUT_OF_REACH]),
            ("Mid", &["from dep.K use y0\n\n", US]),
            ("Mid", &["from t.M {1} use v\n\npub ruleset s = v\n"]),
            ("Mid", &["mod Mid {a} where\npub from t.M {a} use v\n"]),
            ("Mid", &["mod Mid {a} where\npub from t.M {a} use v\n"]),
            ("Mid", &["mod Mid {a} where\npub use t.M {a} as O\n"]),
            ("Mid", &["pub from dep.K use y0\n\n", US]),
            ("Mid", &["pub from t.M t.T.X use s\n"]),
            ("Mid", &["pub from t.M use ", LAWS_USED, "\n"]),
            ("Mid", &["pub from t.M use ", LAWS_USED, "\n"]),
            ("Mid", &["pub from t.M use ℕ, zero, lem\n", N]),
            ("Mid", &["pub from t.M use ℕ, zero, R.f\n", N]),
            ("Mid", &["pub from t.M use ℕ, zero, R\n", N]),
            ("Mid", &["pub from t.M use ℕ, zero, ◌+◌, R, R.◌⊕◌\n", N]),
            ("Mid", &["pub from t.M use ℕ, zero, ◌+◌\n", N]),
            ("Mid", &["pub use t.M as MM\nfrom t.M use ℕ, zero\n", N]),
            ("Mid", &["pub use t.M as MM\npub from t.M use ℕ, zero\n", N]),
            ("Mid", &[US]),
            ("Mid", &[US]),
            ("R", &["from t.F use ℕ, zero\n", N]),
            ("R", &[REC]),
            ("R", &[THROUGH_F]),
            ("R", &[THROUGH_F]),
            ("R", &[THROUGH_F]),
            ("T", &[TYPES, "\nabbrev pub X : Type 0\nX = U\n"]),
            ("T", &[TYPES]),
            ("T", &[TYPES]),
            ("T", &[TYPES]),
            ("T", &[TYPES]),
            ("Ty", &[BESIDE]),
            ("Ty", &[BESIDE]),
            ("Ty", &[BESIDE]),
            ("Ty", &[BESIDE]),
            ("Ty", &[BESIDE]),
            ("U", &[US]),
            ("X", &[NAT]),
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
            .arg("check")
            .arg(dir.join("incr"))
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .env_remove("ANTT_CACHE_DEBUG")
            .expect("a folder of the fixture")
            .expect("antt runs");
            .flatten()
            .output()
            ],
            ],
            ],
            ],
            format!("{t}\nabbrev pub extra : ℕ\nextra = one\n")
            format!("{t}\ninfixl 6 ◌⊞◌\nabbrev pub ◌⊞◌ : ℕ → ℕ → ℕ\nn ⊞ m = n\n")
            match entry.path().is_dir() {
            t.replace(
            t.replace("abbrev pub spare : ℕ\nspare = one\n\n", "")
            t.replace("abbrev pub spare", "abbrev spare")
            }
        "ANTT_HEADER_CASES",
        "H",
        "header-alone",
        "M",
        &[
        &["mod M (X : Type 0) where\n\npub S : Type 0\nS = X\n"],
        ("a-definition-comes", |t| {
        ("a-name-is-passed-on", |t| {
        ("an-operator-comes", |t| {
        ("spare-goes", |t| {
        ("spare-is-private", |t| {
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        .join(format!("antt-test-names-rows-{tag}-{}", std::process::id()));
        .map_or_else(std::env::temp_dir, PathBuf::from)
        // (The `abbrev pub` over the type stands in a module below `M`. In `M` itself it would be refused once the type is private: that rule leaves the
        // module below as a gap. When that is closed, this case wants another road or goes.)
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
        assert_eq!(out.status.code(), Some(0), "{tag}: {said}");
        assert_eq!(read_again_after(tag, edit), 1, "{tag}");
        CASES.iter().map(|case| (case, &Under::PLAIN)),
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: (
        edit: ("@dep/K", &[YS], &["-- nothing left\n"]),
        edit: ("Em", &["pub x : Type 1"], &["x : Type 1"]),
        edit: ("Em", &["x : Type 1"], &["pub x : Type 1"]),
        edit: ("Em", &["x : Type 1"], &["pub x : Type 1"]),
        edit: ("F", &["pub from t.M use one\n"], &[]),
        edit: ("F", &["pub from t.Ty use A"], &["from t.Ty use A"]),
        edit: ("F", &["pub use t.M as A"], &["use t.M as A"]),
        edit: ("F", &["pub use t.M t.T.U as A\n"], &[]),
        edit: ("F/B", &["abbrev pub one : ℕ"], &["abbrev one : ℕ"]),
        edit: ("F/B", &["infixl 6 ◌+◌"], &["infix 6 ◌+◌"]),
        edit: ("F/B", &["pub data Id : Type 0 where\n  it : Id\n\n"], &[]),
        edit: ("F/B", &["unfoldable pub two : ℕ"], &["pub two : ℕ"]),
        edit: ("F/B", &["unfoldable pub two : ℕ"], &["unfoldable two : ℕ"]),
        edit: ("F/B", &["use t.M\n"], &["pub use t.M\n"]),
        edit: ("H", &["infixl 7 ◌*◌"], &["infixl 5 ◌*◌"]),
        edit: ("H", &["infixl 7 ◌⊛◌"], &["infixr 7 ◌⊛◌"]),
        edit: ("H", &["Law, z\n"], &["Law\n"]),
        edit: ("H", &["Law\n"], &["Law, z\n"]),
        edit: ("H", &["Law\n\n"], &["Law\nuse t.Em as a\n"]),
        edit: ("H", &["Law\n\n"], &["Law\nuse t.M as Q\n"]),
        edit: ("H", &["Law\nuse t.Em as a\n"], &["Law\n\n"]),
        edit: ("H", &["Law\nuse t.M as Q\n"], &["Law\n\n"]),
        edit: ("H", &["t.M (t.T.U → t.T.U)"], &["t.M (t.T.V → t.T.U)"]),
        edit: ("H", &["t.M {1}"], &["t.M {2}"]),
        edit: ("H/B", &["\nabbrev pub a : T\na = z\n"], &[]),
        edit: ("H/B", &[LAW], &[LAW, "\nabbrev pub a : T\na = z\n"]),
        edit: ("K", &["pub lem :"], &["lem :"]),
        edit: ("M", &["  infixl 6 ◌⊕◌\n"], &["  infixr 7 ◌⊕◌\n"]),
        edit: ("M", &["  infixl 7 ◌⊕◌\n"], &["  infix 6 ◌⊕◌\n"]),
        edit: ("M", &["  infixl 7 ◌⊕◌\n"], &["  infix 6 ◌⊕◌\n"]),
        edit: ("M", &["  infixl 7 ◌⊕◌\n"], &["  infix 6 ◌⊕◌\n"]),
        edit: ("M", &["  infixl 7 ◌⊕◌\n"], &["  infixl 5 ◌⊕◌\n"]),
        edit: ("M", &["  pub a : N\n"], &["  pub a : N\n  pub b : N\n"]),
        edit: ("M", &["  pub a : N\n"], &["  pub a : N\n  pub b : N\n"]),
        edit: ("M", &["  pub f : ℕ\n"], &["  f : ℕ\n"]),
        edit: ("M", &["  pub f : ℕ\n"], &["  f : ℕ\n"]),
        edit: ("M", &["  pub f : ℕ\n"], &["  f : ℕ\n"]),
        edit: ("M", &["  pub f : ℕ\n"], &["  f : ℕ\n"]),
        edit: ("M", &["  pub f : ℕ\n"], &["  pub f : ℕ → ℕ\n"]),
        edit: ("M", &["  pub f : ℕ\n"], &[]),
        edit: ("M", &["  pub f : ℕ\n"], &[]),
        edit: ("M", &["  pub f : ℕ\n"], &[]),
        edit: ("M", &["  pub f : ℕ\n"], &[]),
        edit: ("M", &["  pub f : ℕ\n"], &[]),
        edit: ("M", &["  pub g : ℕ\n"], &["  pub g : ℕ\n  pub h : ℕ\n"]),
        edit: ("M", &["  pub g : ℕ\n"], &["  pub g : ℕ\n\n-- a comment\n"]),
        edit: ("M", &["  red : C\n"], &[]),
        edit: ("M", &["(A : Type 0)"], &["(A B : Type 0)"]),
        edit: ("M", &["(x : Tag) → D x"], &["(y : Tag) → D y"]),
        edit: ("M", &["(x : Tag) → D x"], &["(y : Tag) → D y"]),
        edit: ("M", &["\ndata U : Type 0 where\n  any : U\n"], &[]),
        edit: ("M", &["abbrev pub a : ℕ\na = zero\n"], &[]),
        edit: ("M", &["abbrev pub a"], &["abbrev a"]),
        edit: ("M", &["Al = Tag\n"], &["Al = Gat\n"]),
        edit: ("M", &["data U"], &["pub data U"]),
        edit: ("M", &["from dep.K use Y\n\n"], &[]),
        edit: ("M", &["infixl 6 ◌*◌"], &["infixl 5 ◌*◌"]),
        edit: ("M", &["infixl 6 ◌+◌"], &["infixr 7 ◌+◌"]),
        edit: ("M", &["infixl 6 ◌+◌\n"], &[]),
        edit: ("M", &["infixl 6 ◌+◌\n"], &[]),
        edit: ("M", &["infixl 6 ◌+◌\n"], &[]),
        edit: ("M", &["infixl 7 ◌*◌"], &["infixl 5 ◌*◌"]),
        edit: ("M", &["infixl 7 ◌*◌"], &["infixr 6 ◌*◌"]),
        edit: ("M", &["mod M {ℓ} where"], &["mod M {ℓ κ} where"]),
        edit: ("M", &["mod M {ℓ} where"], &["mod M {ℓ κ} where"]),
        edit: ("M", &["pub b : C"], &["instance pub b : C"]),
        edit: ("M", &["pub data N"], &["from dep.K use Y\n\npub data N"]),
        edit: ("M", &["pub data N"], &["from dep.K use Y\n\npub data N"]),
        edit: ("M", &["pub S"], &["S"]),
        edit: ("M", &["Tag as T2\n"], &["Tag as T3\n"]),
        edit: ("M", &["unfoldable pub a"], &["pub a"]),
        edit: ("M", &["λ x. D x"], &["λ y. D y"]),
        edit: ("M", &[FQ], &[QF]),
        edit: ("M", &[LAW], &[LAW, Z2]),
        edit: ("M", &[LAW], &[LAW, Z2]),
        edit: ("M", &[LAW], &[LAW, Z2]),
        edit: ("Mid", &["(B → B)"], &["(B → t.T.V)"]),
        edit: ("Mid", &["from dep.K use y0\n\n"], &[]),
        edit: ("Mid", &["pub data U"], &["from dep.K use y0\n\npub data U"]),
        edit: ("Mid", &["pub from dep.K use y0\n\n"], &[]),
        edit: ("Mid", &["pub use t.M as MM"], &["use t.M as MM"]),
        edit: ("Mid", &["t.M {a}"], &["t.M {a + 1}"]),
        edit: ("Mid", &["t.M {a}"], &["t.M {a + 1}"]),
        edit: ("Mid", &["{1}"], &["{2}"]),
        edit: ("T", &["X = U"], &["X = u"]),
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[
        files: &[("F", &[GLOB]), ("F/B", &[KID]), ("R", &[THROUGH_F])],
        files: &[("F", &[GLOB]), ("F/B", &[KID]), ("R", &[THROUGH_F])],
        files: &[("F", &[GLOB]), ("F/B", &[KID]), ("R", &[THROUGH_F])],
        files: &[("F", &[GLOB]), ("F/B", &[KID]), ("R", &[THROUGH_F])],
        files: &[("F", &[GLOB]), ("F/B", &[KID]), ("R", &[THROUGH_F])],
        files: &[("F", &[GLOB]), ("F/B", &[KID]), ("R", &[THROUGH_F])],
        files: &[("H", &[OPENS, "\nabbrev k : W\nk = search (mk)\n"])],
        files: &[("H", &[TREE, FINDS_A_TREE])],
        files: &[("M", &[BY_CASES]), ("H", &[LEAVES_A_BLANK])],
        files: &[("M", &[DEEP_CASES]), ("H", &[MEETS_A_SHARE])],
        files: &[("M", &[LEVELED]), ("H", &["from t.M {1} use v\n", AT_ONE])],
        files: &[("M", &[LEVELED]), ("H", &["use t.M {0} as O\n"])],
        files: &[("M", &[OPS]), ("H", &["from t.M use ℕ, zero, ◌+◌\n", N])],
        files: &[("M", &[REC1]), ("H", &["from t.M use N, R'\n", MAKES])],
        files: &[("M", &[REC]), ("H", &["from t.M use ℕ, zero, R.f\n", N])],
        files: &[("M", &[REC]), ("H", &["from t.M use ℕ, zero, R.f\n", N])],
        files: &[("M", &[REC]), ("H", &["from t.M use ℕ, zero, R.f\n", N])],
        files: &[("M", &[REC]), ("H", &["from t.M use ℕ, zero, R.f\n", N])],
        files: &[("M", &[REC]), ("H", &["from t.M use ℕ, zero, R.f\n", N])],
        files: &[("M", &[REC]), ("H", &["from t.M use ℕ, zero, R.f\n", N])],
        files: &[("M", &[REC]), ("H", &["from t.M use ℕ, zero, R.f\n", N])],
        files: &[("M", &[REC]), ("H", &["from t.M use ℕ, zero, R.f\n", N])],
        files: &[("M", &[SHORT]), ("H", &[SH])],
        files: &[("M", &[WRAP, BINDS, FINDS])],
        files: APPLIED,
        files: APPLIED,
        files: APPLIED,
        for entry in std::fs::read_dir(from)
        let out = Command::new(common::antt_program())
        let said = String::from_utf8_lossy(&out.stderr).into_owned();
        lib_summary(&said, "incr")
        name: "a binder in what a private shorthand stands for gets another name",
        name: "a bound variable is renamed in another module's body, and a kept note shows it",
        name: "a bound variable is renamed in another module's signature, and a stored term holds it",
        name: "a constructor moves to the other type of its mutual block and two use items share a spelling",
        name: "a constructor named by the header alone is removed",
        name: "a data type that a note prints and no text names loses pub, and is printed as a mark",
        name: "a field named by the header alone changes its type",
        name: "a field named by the header alone is removed",
        name: "a fields fixity changes and its reader writes it infix",
        name: "a file takes a module at another level",
        name: "a first run's words show a constructor that comes to share its name",
        name: "a first run's words show a constructor that shares its name no more",
        name: "a glob: a declaration of the parent comes to cover a name that a reader names",
        name: "a glob: a definition that a reader unfolds through an unfoldable glob loses its mark",
        name: "a glob: a leaf that covered a name of the glob's goes",
        name: "a glob: a pub name that no reader names becomes private",
        name: "a glob: an operator of the child's comes to associate otherwise",
        name: "a glob: that name becomes private",
        name: "a glob: that name gets another type",
        name: "a glob: that name is renamed",
        name: "a glob: the child comes to pass a module on",
        name: "a glob: the child gains a name that a second glob brings too",
        name: "a glob: the child gains a name that the parent's own text found in the prelude",
        name: "a glob: the child gains a private name",
        name: "a glob: the child gains a pub name",
        name: "a glob: the child loses the pub name that a reader names",
        name: "a glob: the module that shares its name with a record that a glob brings gains a name that a field covers",
        name: "a glob: turned round that name goes",
        name: "a library comes into reach through an import and a note shows a variable of its name",
        name: "a line among declarations gives another term",
        name: "a module is passed on at another level",
        name: "a module row named by the header alone loses pub",
        name: "a module row of the fields name comes",
        name: "a module that is applied gains a level",
        name: "a module that is given a term gains a parameter",
        name: "a name brought twice comes to clash",
        name: "a name for a module and a record: such a pair comes",
        name: "a name for a module and a record: the module gets its first public row under a reader that prints",
        name: "a name for a module and a record: the module's row loses pub under a reader that prints nothing",
        name: "a name for a module and a record: the record gains a field spelled like what a note prints behind the name",
        name: "a name for a module and a record: the record's row loses pub",
        name: "a name is passed on at another level",
        name: "a name is passed on at another term",
        name: "a name named by the header alone is removed",
        name: "a name that a line with terms brings becomes an instance",
        name: "a path that passes a term behind a qualifier: a field comes to cover it",
        name: "a path that passes a term behind a qualifier: its item loses pub",
        name: "a path that passes a term behind a qualifier: its row goes",
        name: "a private use of a field and a module below writes it infix",
        name: "a pub rulesets member is pub by another table than the one that names it",
        name: "a pub rulesets member of another module loses pub",
        name: "a set's member comes at another level",
        name: "a shorthand that a note prints and no text names loses pub",
        name: "a statement that the text no longer makes true",
        name: "a witness for Brought: a qualifier comes for the constructor's module",
        name: "a witness for Brought: an operator that a note prints, and that the header brings, comes to bind looser",
        name: "a witness for Brought: such an operator comes to associate to the other side",
        name: "a witness for Brought: the file's own header comes to bring the constructor that a note prints",
        name: "a witness for Brought: the file's own operator, which a note prints and its declaration does not write, comes to bind looser",
        name: "a witness for Brought: turned round the header brings it no longer",
        name: "a witness for Brought: turned round the qualifier goes",
        name: "a witness for ConShared: a second data type comes with a constructor of the name that a note prints",
        name: "a witness for ConShared: the same and the header brings the type",
        name: "a witness for ConShared: the same through a module that passes the names on",
        name: "a witness for HeaderBrings: a glob comes to bring a name spelled like a made-up name that a note shows",
        name: "a witness for HeaderBrings: the file's own header comes to bring a qualifier spelled like a made-up name that a note shows",
        name: "a witness for HeaderBrings: turned round the glob brings it no more",
        name: "a witness for HeaderBrings: turned round the qualifier goes",
        name: "a witness for Iface: a record gains a field and a value of it is made by another name in the same module",
        name: "a witness for Iface: the same and the value is made in another module",
        name: "a witness for ModuleNamed: a qualifier spelled like a library that comes to be reached pub",
        name: "a witness for NameTaken: an item comes of the name of a variable that a note shows and the clause does not write",
        name: "a witness for Standing: two definitions that a reader compared change places",
        name: "a λ's variable is renamed in another module's body",
        name: "an argument of a line comes to be refused",
        name: "an empty view and a binder of the qualifiers name",
        name: "an item out of reach comes to be passed on under an as name",
        name: "an open at the top of a file and a field goes",
        name: "an open line brings a field that nobody uses and it loses pub",
        name: "an opened operator, which a note prints and its declaration does not write, comes to associate to the other side",
        name: "an operator brought and never used changes its fixity",
        name: "control no edit that matters",
        name: "it loses pub",
        name: "pub use of a member and a reader of that",
        name: "the as name becomes another",
        name: "the control the field that loses pub is used",
        name: "the field loses pub",
        name: "the fixity of a field brought by the header alone",
        name: "the infix line of a brought operator goes and a reader writes it infix",
        name: "the library comes two modules down",
        name: "the librarys one module loses its last item",
        name: "the line of a set's member leaves its block",
        name: "the module behind a qualifier that is spelled like a made-up name gets its first public row",
        name: "the record becomes a data type of that name",
        name: "the record gains a field and the header names another",
        name: "the record gains a parameter",
        name: "the record is passed on so the member is of a module not imported",
        name: "the record itself is removed",
        name: "the same and a declaration uses it at the type that stays",
        name: "the same and a declaration uses the shared name",
        name: "the same and no field is used",
        name: "the same and the reader brings it and never writes it",
        name: "the same and two fields change names",
        name: "the same behind a module that passes its names on",
        name: "the same brought as another name",
        name: "the same in one file: a group's record",
        name: "the same not pub",
        name: "the same passed on and the two change types",
        name: "the same through a pub use of the member",
        name: "the same through a pub use",
        name: "the same through a row that denotes a module",
        name: "the words at a first run's limit show a constructor that comes to share its name",
        name: "turned round it loses its only public row",
        name: "turned round not pub",
        name: "turned round the as name goes",
        name: "turned round the library goes out of reach",
        name: "turned round the library is no longer reached pub",
        name: "two operators brought and one gains a part of the other",
        name: "two qualifiers and the first loses the row",
        name: "unfoldable passed on and the mark goes",
        name: "what such a private shorthand stands for changes",
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/surface/libraries/incr");
        std::fs::create_dir_all(to).expect("a folder");
        t.replace("\nuse incr.Twins as T\n", "\npub use incr.Twins as T\n")
        t.replace("abbrev pub kept : ℕ", "pub kept : ℕ")
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: false,
        two_libraries: true,
        two_libraries: true,
        two_libraries: true,
        two_libraries: true,
        two_libraries: true,
        two_libraries: true,
        two_libraries: true,
        two_libraries: true,
        {
        }
        }),
        }),
        }),
        }),
        }),
    "\nabbrev pub thm : (r : R) → Id ℕ (r ⊕ zero + suc zero) (suc zero)\nthm r = refl\n";
    "from t.M use R, In, mk\n\npub k : (a : R) → (R → In a) → R\nk a h = mk _ h\n";
    "mod M (A : Type 0) where\n\npub S : Type 0\nS = A\n\npub s : A → S\nunfolding S\ns a = a\n";
    (
    (
    ("F", &["pub use t.M t.T.U as A\npub from t.Ty use A\n"]),
    ("T", &[TYPES]),
    ("Ty", &[BESIDE]),
    ),
    ),
    );
    // (`ANTT_HEADER_CASES=words` runs only the cases whose names hold those words)
    // (`mk` names the record by another name, so the only read of the record's declaration is the kernel's: `Iface`)
    // (A header looks at a constructor's OWN type: two `use` items may share a spelling only if they are constructors of different types. A
    // (A variable keeps off an item's name unless it is the one that text can write by that name, so the clause must not write the
    // (An `open` line looks at a field's `pub` mark, whether or not a declaration then uses the field.)
    // (no note moves here: the name goes into the implicit argument of `box`, in the term that `H`'s file stores)
    // (No path leads from `H` to `M.Kid`. The note on `k` prints `Tag`: in a mark, or through the row by which `M` passes it on under another name. No read of `H`'s asks
    // (No read holds this one: the names that `open` lines above a declaration bring are in its record's key, each with its fixity. Its `k` is that of
    // (Only a declaration's saved record holds a read of this kind, so the file that is edited is the noted one's own: its header,
    // (the control of the two before)
    // (the controls of the two before: a declaration uses the shared name)
    // (the steps that solve the implicit `m` go by which of the two is unfolded first)
    // (What is learned by GOING THROUGH a table. The reader stands below `K.M` and `K`. It names `lem` by `K.M`'s private row, and the set may be
    // (Which spellings a header brings goes by its text alone, but for a glob. At first it went by the rows behind the qualifier,
    // `FINDS_A_TREE` without `pub`, since all that it names is private.)
    // `M`'s table for a spelling that may come: its checked file is held to the answer itself.)
    // `pub` because `K`'s table lists `lem` as `pub`: a row that the reader never asked for by name.)
    // A glob, `from a.b use *`. What it brings is not in the header's text: the checked file of the module that has it is held to the whole of what
    // A row that denotes a MODULE costs more, though no text goes through it: behind it an item could be written, `Names.T.x`. So a module whose
    // and these two failed: the note in `H`'s checked file kept the old name.)
    // constructor's stable name has the first type of its declaration alone.)
    // header has a qualifier for this one, and whose report prints an item, is read again: NamesPrinted.
    // it may see of the child's table, and that module's readers to the rows that they asked it for.
    // terms that a checked file stores. All four differed by a checked file's bytes until the cache's hashes covered the names.
    // The names of bound variables. A content hash leaves them out, and what is kept holds them: a note's words, and the
    // variable. In a checked file such a read of the module's own names is left out, so the file that is edited is the noted one's own.)
    // with no line moved.)
    ];
    all_tell_the_same(
    assert!(used > 1, "{used}");
    assert_eq!(a_module_row, 2);
    assert_eq!(run().loaded, 0, "{tag}: the cache was not empty");
    assert_ne!(before, after, "{tag}: the edit changed nothing");
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    Case {
    copy(&fixture, &dir.join("incr"));
    fn copy(from: &Path, to: &Path) {
    for (tag, edit) in unused {
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let a_module_row = read_again_after("a-module-row-comes", |t| {
    let after = edit(&before);
    let before = std::fs::read_to_string(&names).expect("Names.antt");
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let fixture =
    let names = dir.join("incr/src/Names.antt");
    let run = || {
    let unused: [(&str, Edit); 5] = [
    let used = read_again_after("kept-is-abstract", |t| {
    let warm = run();
    std::fs::write(&names, after).expect("Names.antt");
    type Edit = fn(&str) -> String;
    warm.modules - warm.loaded
    }
    }
    });
    });
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    };
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//! `ANTT_HEADER_CASES` picks the cases.
//! A case named "a witness for K: …" is there to fail if reads of kind K (`antt_elab::incr::ReadKind`) stopped being written down while
//! declaration uses, a record's field, a fixity, a row that denotes a module, a qualifier spelled as a library is named.
//! Eighteen of the cases failed when they were written. In twelve the cache said yes to a text that a check from
//! every other kind still was. The tree has no switch for that: a scratch build outside it drops one kind at a time, and
//! How a case is run, and what must be the same: `common/edited.rs`.
//! In the other six nothing is refused, and a kept file's bytes had gone stale (in four of them, the words of a note).
//! made up one by one, most of them for a thing that such a line ALONE looks at, or that a report prints and no text writes: a name that no
//! scratch refuses; in one of those it accepted a theorem whose statement, as the text read after the edit, its proof did not prove.
//! The incremental oracle makes every edit of its kinds in one fixture library. These are cases that were
//! The last test is of the other side, which the cases cannot see: that a row which nobody uses costs nobody anything.
//! What a module's HEADER and its `open` lines learn of other modules is held by the module's checked file (docs/packaging.md §4.3a).
/// [`NAT`] and a record whose body declares a fixity for a field.
/// [`NAT`] and a record with two fields.
/// [`NAT`] and an operator with its fixity.
/// [`NAT`] and two definitions: a child of the module `F`.
/// [`NAT`], `◌+◌`, and a record with a field that is an operator.
/// [`NOTED`] with `a` and `b` implicit, so that the clause does not write them.
/// [`NOTED`] with `a` and `b` written by another declaration alone: the clause has `_` for them, so in the note `a` is a name that antt makes
/// [`NOTED`] with `dep` for the variable `a`: the second library's name.
/// `F` passes on a module that is given a term. The note on `k` prints variables alone, one of them spelled like the qualifier.
/// `F` passes on all that its child `B` has.
/// `h` is admitted with a note, "`rw` took the first instance … `g a t.M.z`", whose spellings of the variable `a` and the constructor `z` go by
/// A data type and a definition of it, for a report to print.
/// A data type of three constructors, a name for it, and a law whose statement holds the constructor `z`.
/// A declaration that uses nothing but `ℕ` and `zero`.
/// A family by cases, and a text whose blank only a second run solves. The first run's words show the cases.
/// A header whose qualifier is spelled as the second library is named. The note on `k` prints `t0`, behind the qualifier or whole.
/// A module over a type, and what takes it at `U`.
/// a module read again for nothing tells the truth too. The last edit is the control: a row that readers do bring in.
/// A module that says nothing of interest.
/// A module with a level that its names do not show.
/// A module with one private item.
/// A record with a binary field, a value of it that does not unfold, and an `open` line that names the field as an operator, with a fixity line
/// A row that comes, goes or changes, and that no text names and no report prints, costs its module's readers nothing: the edited module
/// A second data type with a constructor `z`.
/// A shorthand `Al`, a public shorthand for a type that names it, and a definition with an implicit argument that nothing written tells.
/// A statement that holds by computation while `⊕` binds tighter than `+`, and not otherwise.
/// A type whose body binds `x`, and a value whose implicit argument a search solves to it.
/// A type, a public shorthand for a type that names it, and a definition with an implicit argument that nothing written tells.
/// alone is read again (the fixture's README, "Names: a `pub` definition ..."). The incremental oracle cannot see this:
/// As [`ROP`], with a `◌+◌` that gives its second argument.
/// for the name. `W` holds a tree of the field, written by projections, so that it says the same whatever the fixity.
/// How many modules of the incremental oracle's fixture library are read again after `edit` of its module `Names`: those that a check
/// Likewise, but the first run meets its share of steps under `ff`'s deep cases, and its words show `any`.
/// Makes a value of the record of [`REC1`], which it names by the other name alone.
/// Names `one` through `F`.
/// Names neither `Al` nor `Tag`. The note on `k` prints the proof, `mk` at `Al`: by its name, or, if `Al` is private, as what it stands for.
/// Names no `Tag`. The note on `k` prints the proof, `mk` at `Tag`.
/// over the cache does not take from it.
/// parentheses around the product if `◌*◌` does not bind tighter.
/// Passes two rows of `M` on.
/// The last line of [`LAWS`].
/// The natural numbers under other names, a record of one field, and a name for the record.
/// The natural numbers, which most of the cases' modules begin with.
/// The note on `k` shows what the search found, with the implicit argument: `mk {A = (x : t.M.Tag) → t.M.D x}`.
/// The one module of the second library.
/// Three data types, for a type that binds a variable.
/// Two data types of one declaration.
/// Two definitions that say the same, in one order and in the other.
/// Two operators that are constructors, with their fixities; a type that holds a tree of them, written prefix, so that it says the same
/// Two records, and a module that passes each on under the name that it gives a module too: `A` for `M`, `B` for `Em`.
/// up from the hint.
/// what surrounds `h`. The note is kept in the module's checked file.
/// What the noted module's header brings of [`LAWS`]: neither `N` nor `z`.
/// whatever the fixities; and a value whose implicit argument a search solves to that tree.
/// Writes neither operator. The note on `k` shows what the search found, with the implicit argument: `mk {e = x + x * x}`, or with
/// Writes the field infix beside `◌+◌`: how it is read goes by the two fixities.
];
];
const AB: &str = "pub from t.M use Tag, t0\n\npub data U : Type 0 where\n  u : U\n";
const APPLIED: &[(&str, &[&str])] = &[
const AT_ONE: &str = "\npub k : t.M.T {1}\nk = v\n";
const AT_U: &str = "\npub k : t.T.U → t.M.S (t.T.U → t.T.U)\nk x = s (λ y. x)\n";
const BESIDE: &str = "pub record A : Type 1 where\n  pub f : Type 0\n\npub record B : Type 1 where\n  pub f : Type 0\n";
const BINDS: &str = "abbrev pub W : Type 0\nW = Wrap ((x : Tag) → D x)\n\nabbrev pub mk : {A : Type 0} → Wrap A\nmk = w\n";
const BY_CASES: &str = "pub data R : Type 0 where\n  any : R\n  one : R\n\nabbrev pub In : R → Type 0\nIn any = R\nIn one = R → R\n\npub mk : (r : R) → (R → In r) → R\nmk r h = r\n";
const CASES: &[Case] = &[
const DEEP_CASES: &str = "pub data U : Type 0 where\n  uz : U\n  us : U → U\npub data Bool : Type 0 where\n  true false : Bool\npub data List : Type 0 where\n  nil : List\n  cons : U → List → List\npub data R : Type 0 where\n  any : R\n  one : R\npub data W : Type 0 where\n  w : R → W\npub data Tag (a : U) : Type 0 where\n  tag : Tag a\npub data Two (a : W) (b : Bool) : Type 0 where\n  two : Two a b\nabbrev pub d : W\nd = w any\nabbrev pub length : List → U\nlength nil = uz\nlength (cons x xs) = us (length xs)\nabbrev pub not : Bool → Bool\nnot true = false\nnot false = true\nabbrev pub even : U → Bool\neven uz = true\neven (us n) = not (even n)\nabbrev pub dbl : U → U\ndbl uz = uz\ndbl (us n) = us (us (dbl n))\nabbrev pub big : U\nbig = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (us uz)))))))))))))))))\npub same : (l : List) → Tag (length l) → U\nsame l t = uz\nabbrev pub ff : List → Bool\nff nil = true\nff (cons x nil) = even big\nff (cons x (cons y l)) = false\npub tagf : {r : R} → (l : List) → Two (w r) (ff l) → U\ntagf l k = uz\n";
const FINDS: &str = "\nabbrev pub k : W\nk = search (mk)\n";
const FINDS_A_TREE: &str = "\nabbrev pub k : W\nk = search (mk)\n";
const FQ: &str = "abbrev pub f : N → N\nf n = n\n\nabbrev pub q : N → N\nq n = n\n";
const GLOB: &str = "mod B\npub from t.F.B use *\n";
const HD: &str = "use t.M as dep\nuse t.Mid\n\nabbrev pub k : dep.Tag\nk = search (dep.t0)\n";
const KID: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pub one : ℕ\none = suc zero\n\nunfoldable pub two : ℕ\ntwo = suc one\n";
const LAW: &str = "Law g = (n : T) → g n z ≡ n\n";
const LAWS: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n  o : N\n\nabbrev pub T : Type 0\nT = N\n\nabbrev pub naught : T\nnaught = z\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ : T → T → Type 0\na ≡ b = (i : 𝕀) → T [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub Law : (T → T → T) → Type 0\nLaw g = (n : T) → g n z ≡ n\n";
const LAWS_USED: &str = "T, naught, ◌≡◌, Law";
const LEAVES_A_BLANK: &str =
const LEVELED: &str = "mod M {ℓ} where\n\npub data U : Type 0 where\n  u : U\n\npub T : Type 0\nT = U\n\npub v : T\nunfolding T\nv = u\n";
const MAKES: &str = "\nabbrev pub mk : N → R'\nmk n = record { a = n }\n";
const MEETS_A_SHARE: &str = "from t.M use U, List, Tag, Two, d, length, same, ff, tagf\n\npub k : (xs : List) → Tag (length xs) → Two d (ff xs) → U\nk xs tl tf =\n  let l0 : List = _ in\n  let u : U = same _ tl in\n  let uf : U = tagf l0 tf in\n  let e : Id List l0 xs = refl in\n  u\n";
const MUT: &str = "mutual\n  pub data T : Type 0 where\n    t0 : T\n  pub data F : Type 0 where\n    f0 : F\n    f1 : F\n";
const N: &str = "\nabbrev pub n : ℕ\nn = zero\n";
const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
const NOTED: &str = "\nabbrev pub h : (g : T → T → T) (e : Law g) (P : T → T → Type 0) (a b : T)\n    → P a (g b naught) → P (g a naught) (g b naught)\nh g e P a b x = rw e x\n";
const NOTED_DEP: &str = "\nabbrev pub h : (g : T → T → T) (e : Law g) (P : T → T → Type 0) (dep b : T)\n    → P dep (g b naught) → P (g dep naught) (g b naught)\nh g e P dep b x = rw e x\n";
const NOTED_HINTED: &str = "\nabbrev pub Sg : (T → T → T) → Type 1\nSg g = (e : Law g) (P : T → T → Type 0) (a b : T) → P a (g b naught) → P (g a naught) (g b naught)\n\n\
const NOTED_IMPLICIT: &str = "\nabbrev pub h : (g : T → T → T) (e : Law g) (P : T → T → Type 0) {a b : T}\n    → P a (g b naught) → P (g a naught) (g b naught)\nh g e P x = rw e x\n";
const OPENS: &str = "data E : Type 0 where\n  x : E\n\nrecord R : Type 0 where\n  mul : E → E → E\n\nv : R\nv = record { mul = λ p q. p }\n\n\
const OPS: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\n◌+◌ n m = n\n";
const OUT_OF_REACH: &str = "pub data Tag : Type 0 where\n  tag : Tag\n\npub data Wrap (A : Type 0) : Type 0 where\n  w : Wrap A\n\n\
const OVER_A_TYPE: &str =
const PAIRS: &str = "pub use t.M as A\npub use t.Em as B\npub from t.Ty use A\npub from t.Ty use B\n\nabbrev pub y : Type 1\ny = Type 0\n";
const PRINTS_NOTHING: &str = "use t.F\n\nabbrev pub k : Type 1\nk = F.y\n";
const QF: &str = "abbrev pub q : N → N\nq n = n\n\nabbrev pub f : N → N\nf n = n\n";
const REC1: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub record R : Type 0 where\n  pub a : N\n\nabbrev pub R' : Type 0\nR' = R\n";
const REC: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub record R : Type 0 where\n  pub f : ℕ\n  pub g : ℕ\n";
const RECOP: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub record R : Type 0 where\n  infixl 6 ◌⊕◌\n  pub ◌⊕◌ : ℕ → ℕ → ℕ\n  pub g : ℕ\n";
const ROP2: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\n◌+◌ n m = m\n\npub record R : Type 0 where\n  infixl 7 ◌⊕◌\n  pub ◌⊕◌ : ℕ → ℕ\n  pub g : ℕ\n";
const ROP: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\n◌+◌ n m = n\n\npub record R : Type 0 where\n  infixl 7 ◌⊕◌\n  pub ◌⊕◌ : ℕ → ℕ\n  pub g : ℕ\n";
const SH: &str = "from t.M use W, mk\n\nabbrev pub k : W\nk = search (mk)\n";
const SH_THROUGH: &str = "from t.M use W, mk\n\nabbrev pub k : W\nk = search (mk)\n";
const SHORT: &str = "pub data Tag : Type 0 where\n  tag : Tag\n\npub data Wrap (A : Type 0) : Type 0 where\n  w : Wrap A\n\n\
const SHUT: &str = "x : Type 1\nx = Type 0\n";
const TAGS: &str = "pub data Tag : Type 0 where\n  tag : Tag\n  more : Tag → Tag → Tag\n\nabbrev pub t0 : Tag\nt0 = tag\n";
const THM: &str =
const THROUGH_F: &str = "use t.F\n\nabbrev pub k : F.ℕ\nk = F.one\n";
const TREE: &str = "infixl 6 ◌+◌\ninfixl 7 ◌*◌\npub data E : Type 0 where\n  x : E\n  ◌+◌ : E → E → E\n  ◌*◌ : E → E → E\n\n\
const TYPES: &str = "pub data U : Type 0 where\n  u : U\n\npub data V : Type 0 where\n  v : V\n";
const US: &str = "pub data U : Type 0 where\n  u : U\n";
const USES: &str = "\nabbrev pub k : R → ℕ\nk r = r ⊕ zero + zero\n";
const WRAP: &str = "pub data Tag : Type 0 where\n  tag : Tag\n\npub data D : Tag → Type 0 where\n  d : (t : Tag) → D t\n\npub data Wrap (A : Type 0) : Type 0 where\n  w : Wrap A\n\n";
const YS: &str = "pub data Y : Type 0 where\n  y0 : Y\n  y1 : Y\n";
const Z2: &str = "\npub data U : Type 0 where\n  z : U\n";
fn a_check_over_the_cache_tells_what_a_check_from_scratch_tells() {
fn a_row_that_nobody_uses_has_its_own_module_alone_read_again() {
fn read_again_after(tag: &str, edit: fn(&str) -> String) -> usize {
mod common;
use common::edited::{Case, Under, all_tell_the_same};
use common::lib_summary;
use std::path::{Path, PathBuf};
use std::process::Command;
}
}
}
