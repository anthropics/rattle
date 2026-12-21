












































                        "from t.M use T, naught\n\npub first : T\nfirst = naught\n\npub k : (a : T) → T\nk _ = ?\n",
                        "pattern abbrev pub Naught : ℕ\nNaught = zero\n\n-- more\n",
                        .filter(|line| !line.starts_with("use ") && !line.starts_with("from "));
                        .lines()
                        NAT,
                    "    k1 : Bool → Bool → Bool\n    k1 x y = elim x as (λ _. M) [ true ↦ false | false ↦ true ]\n",
                    "    k2 : Bool → Bool → Bool\n    k2 x y = elim x as (λ _. M) [ true ↦ false | false ↦ true ]\n\n",
                    "\n\nabbrev pub first : T\nfirst = naught\n",
                    "\n\nabbrev pub first : T\nfirst = naught\n\n",
                    "\n\nabbrev pub h : (g : T → T → T) (e : Law g) (P : T → T → Type 0) {a b : T}\n    → P a (g b naught) → P (g a naught) (g b naught)\nh g e P x = rw e x\n",
                    "\n\nabbrev pub h : (g : T → T → T) (e : Law g) (P : T → T → Type 0) {a b : T}\n    → P a (g b naught) → P (g a naught) (g b naught)\nh g e P x = rw e x\n",
                    "\n\nabbrev pub h : (g : T → T → T) (e : Law g) (P : T → T → Type 0) {a b : T}\n    → P a (g b naught) → P (g a naught) (g b naught)\nh g e P x = rw e x\n",
                    "\n\nabbrev pub h : (g : T → T → T) (e : Law g) (P : T → T → Type 0) {K b : T}\n    → P K (g b naught) → P (g K naught) (g b naught)\nh g e P x = rw e x\n",
                    "\n\nabbrev pub h : (g : T → T → T) (e : Law g) (P : T → T → Type 0) {Q b : T}\n    → P Q (g b naught) → P (g Q naught) (g b naught)\nh g e P x = rw e x\n",
                    "\n\nabbrev pub h : (g : T → T → T) (e : Law g) (P : T → T → Type 0) {Q b : T}\n    → P Q (g b naught) → P (g Q naught) (g b naught)\nh g e P x = rw e x\n",
                    "\n\nabbrev pub h : (g : T → T → T) (e : Law g) (P : T → T → Type 0) {Q b : T}\n    → P Q (g b naught) → P (g Q naught) (g b naught)\nh g e P x = rw e x\n",
                    "\n\nabbrev pub h : (g : T → T → T) (e : Law g) (P : T → T → Type 0) {Q b : T}\n    → P Q (g b naught) → P (g Q naught) (g b naught)\nh g e P x = rw e x\n",
                    "\n\nabbrev pub Sg : (T → T → T) → Type 1\nSg g = (e : Law g) (P : T → T → Type 0) (c b : T) → P c (g b naught) → P (g c naught) (g b naught)\n",
                    "\nabbrev pub h : (g : Type 0 → N) (e : (A : Type 0) → g A ≡ N.o) (P : N → N → Type 0) (a : N) (B : Type 0)\n    → P N.o (g B) → P (g (N.z ≡ a)) (g B)\nh g e P a B x = rw e x\n",
                    "\nabbrev pub idf : {X : Type 0} → X → X\nidf x = x\n",
                    "\nfrom t.S use Sg\nuse t.Em as a\n",
                    "\nfrom t.S use Sg\nuse t.Em as a\n",
                    "\npub f-id : (n : ℕ) → f n ≡ n\nunfolding f\nf-id n = rfl\n",
                    "\npub thm : (n : ℕ) → f n ≡ n\nunfolding f\nthm n = rfl\n",
                    "\npub thm : (n : ℕ) → suc (f n) ≡ suc n\nunfolding f\nthm n = rfl\n",
                    "\npub thm : (n : ℕ) → unfold f in (f n ≡ n)\nunfolding f\nthm n = rfl\n",
                    "abbrev pub a : ℕ\na = zero\n\nabbrev pub b : ℕ\nb = zero\n",
                    "abbrev pub a : ℕ\na = zero\n\nabbrev pub b : ℕ\nb = zero\n",
                    "abbrev pub F : (Bool → Bool → Bool) × (Bool → Bool → Bool)\nF = (k1, k2)\n  where\n    M : Type 0\n    M = Bool\n",
                    "abbrev pub of_l : (x : Bool) → P (F.0 x true)\nof_l x = p1\n\nabbrev pub of_r : (x : Bool) → P (F.1 x true)\nof_r x = p2\n",
                    "from t.A use ℕ, zero, suc, p\npub from t.A use ℕ, zero\n\n",
                    "from t.B use ab\n\nabbrev pub ab2 : ℕ → ℕ\nab2 n = ab n\n",
                    "from t.B use ab\n\npub thm : (n : ℕ) → ab n ≡ n\nthm n = rfl\n",
                    "from t.B use ab\n\npub thm : (n : ℕ) → ab n ≡ n\nunfolding f\nthm n = rfl\n",
                    "from t.B use addk\n\npub thm : addk zero (suc zero) ≡ zero\nthm = rfl\n",
                    "from t.B use f, f-id\n",
                    "from t.B use f\n\nabbrev pub a1 : ℕ → ℕ\na1 n = suc n\n",
                    "from t.B use gg\n\npub thm : (n : ℕ) → gg n ≡ f n\nunfolding gg\nthm n = rfl\n",
                    "from t.B use gg\n\npub thm : (n : ℕ) → gg n ≡ n\nunfolding gg\nthm n = rfl\n",
                    "from t.B use idf\n\npub k : ℕ\nk = idf {X = ℕ} zero\n",
                    "from t.B use Pos, pos-suc, k-id\n\npub ruleset S = (k-id, pos-suc)\n",
                    "from t.B use Pos, pos-suc, k-id\n\npub thm : (n : ℕ) → h (suc n) ≡ suc n\nthm n = rw (k-id, pos-suc) rfl\n",
                    "from t.B use R\n\npub r : R\nr = record { a = zero; b = zero }\n",
                    "from t.B use R\n\npub r : R\nr = record { a = zero; b = zero }\n",
                    "from t.B use ℕ, Ok\nfrom t.M use S\n\npub thm : (n : ℕ) → Ok n\nthm n = search S\n",
                    "from t.B use ℕ, Ok\nfrom t.M use S\n\npub thm : (n : ℕ) → Ok n\nthm n = search S\n",
                    "from t.B use ℕ, zero, suc, ◌≡◌, rfl, f-id\nfrom t.M use ab2\n\npub thm : (n : ℕ) → suc (ab2 n) ≡ suc n\nthm n = rw f-id rfl\n",
                    "from t.B use ℕ, zero, suc, ◌≡◌, rfl, p, f, f-id, Two, two\n\npub thm : (a b : ℕ) → Two (f (p a)) (f (suc b))\nthm a b = rw f-id (two (f (p a)) (suc b))\n",
                    "from t.B use ℕ, zero, suc, ◌≡◌, rfl, p, h, c-id\n\npub thm : (n : ℕ) → p (suc zero) ≡ suc zero → suc (h n) ≡ suc n\nthm n hyp = simp (c-id n (suc zero)) rfl\n",
                    "from t.B use ℕ, zero, Vc, v0, v1\n\npub k : Vc zero → ℕ\nk v0 = zero\nk (v1 n) = zero\n",
                    "from t.B use ℕ, ◌≡◌, rfl, ab\n\npub thm : (n : ℕ) → ab n ≡ n\nunfolding ab\nthm n = rfl\n",
                    "from t.B use ℕ, ◌≡◌, rfl, ab\n\npub thm : (n : ℕ) → ab n ≡ n\nunfolding ab\nthm n = rfl\n",
                    "from t.B use ℕ, ◌≡◌, rfl, ab\n\npub thm : (n : ℕ) → ab n ≡ n\nunfolding ab\nthm n = rfl\n",
                    "from t.B.Kid use f\n\npub thm : (n : ℕ) → f n ≡ n\nunfolding f\nthm n = rfl\n",
                    "from t.C use N, z, D, get, ◌≡◌, rfl\nfrom t.L use n_d, m_d\n\nabbrev pub x : N\nx = get N\n\npub thm : x ≡ z\nthm = rfl\n",
                    "from t.C use N, z, D, get, ◌≡◌, rfl\nfrom t.L use n_d, m_d\n\nabbrev pub x : N\nx = get N\n\npub thm : x ≡ z\nthm = rfl\n",
                    "from t.C use N, z, D, get, ◌≡◌, rfl\nfrom t.L use O, o_d, pr_d, n_d\n\nabbrev pub x : O × N\nx = get (O × N)\n\npub e : x.1 ≡ z\ne = rfl\n",
                    "from t.C use N, z, D, get, ◌≡◌, rfl\nfrom t.L use T, t_d, T2, t2_d\n\nabbrev pub x : N\nx = get N\n",
                    "from t.C use N, z, D, get, ◌≡◌, rfl\nfrom t.M use n_d, m_d\n\nabbrev pub x : N\nx = get N\n\npub thm : x ≡ z\nthm = rfl\n",
                    "from t.C use N, z, D, get, ◌≡◌, rfl\nfrom t.P use pr\n\npub x : get N ≡ get N\nx = rfl\n",
                    "from t.C use N, z, D\npub mod K\n\ninstance abbrev pr : D N\npr = record { value = z }\n",
                    "from t.C use N, z, s, D\n\nabbrev pub T : Type 0\nT = N\n\ninstance abbrev pub t_d : D T\nt_d = record { value = z }\n\npub data O : Type 0 where\n  o : O\n\nabbrev pub T2 : Type 0\nT2 = O\n\ninstance abbrev pub t2_d : D T2\nt2_d = record { value = o }\n",
                    "from t.C use N, z, s, D\n\ninstance abbrev pub k_d : D N\nk_d = record { value = z }\n",
                    "from t.C use N, z, s, D\n\ninstance abbrev pub n_d : D N\nn_d = record { value = z }\n\nabbrev pub m_d : D N\nm_d = record { value = s z }\n",
                    "from t.C use N, z, s, D\n\ninstance abbrev pub n_d : D N\nn_d = record { value = z }\n\nabbrev pub m_d : D N\nm_d = record { value = s z }\n",
                    "from t.C use N, z, s, D\n\ninstance abbrev pub n_d : D N\nn_d = record { value = z }\n\nabbrev pub m_d : D N\nm_d = record { value = s z }\n",
                    "from t.C use N, z, s, D\n\ninstance abbrev pub n_d : D N\nn_d = record { value = z }\n\ninstance abbrev pub m_d : D N\nm_d = record { value = s z }\n",
                    "from t.C use N, z, s, D\n\npub data O : Type 0 where\n  o : O\n\ninstance abbrev pub o_d : D O\no_d = record { value = o }\n\ninstance abbrev pub pr_d : {A B : Type 0} ⦃a : D A⦄ ⦃b : D B⦄ → D (A × B)\npr_d ⦃a⦄ ⦃b⦄ = record { value = (a.value, b.value) }\n\ninstance abbrev pub n_d : D N\nn_d = record { value = z }\n",
                    "from t.C use N, z, s, D\n\npub record W : Type 0 where\n  pub f : ⦃d : D N⦄ → N\n\nabbrev pub w : W\nw = record { f = λ ⦃d⦄. d.value }\n\ninstance abbrev pub n_d : D N\nn_d = record { value = z }\n",
                    "from t.C use N, z, s, ◌≡◌, rfl\n\npub record R : Type 0 where\n  pub a : N\n  pub b : N\n\nabbrev pub r : R\nr = record { a = z; b = z }\n",
                    "from t.C use N, z, s, ◌≡◌, rfl\nfrom t.L use zz\n\nabbrev pub f : N → N\nf zz = s z\n\npub e : f (s z) ≡ s z\ne = rfl\n",
                    "from t.C use N, z, s, ◌≡◌, rfl\nfrom t.Ln use Q, q\n\nabbrev pub y : N\ny = q.1\n\npub e : y ≡ s z\ne = rfl\n\nopen q use 0 as n0, «1» as n1\n\npub e2 : n1 ≡ s z\ne2 = rfl\n",
                    "from t.C use N, z, s, ◌≡◌, rfl\nfrom t.Lo use R, r\n\nopen r use a, b as c, ◌+◌\n\nabbrev pub y : N\ny = c\n\npub e : (c + z + z) ≡ s z\ne = rfl\n",
                    "from t.C use N, z, s, ◌≡◌, rfl\nfrom t.Lo use R, r\n\nopen r use a, b as c, ◌+◌\n\nabbrev pub y : N\ny = c\n\npub e : (c + z + z) ≡ s z\ne = rfl\n",
                    "from t.C use N, z, s\n\npub record Q : Type 0 where\n  pub 0 : N\n  pub 1 as one : N\n  pub ok : N\n\nabbrev pub q : Q\nq = record { 0 = z; 1 = s z; ok = z }\n",
                    "from t.C use N, z, s\n\npub record R : Type 0 where\n  pub a : N\n  pub b : N\n  infixl 6 ◌+◌\n  pub ◌+◌ : N → N → N\n\nabbrev pub r : R\nr = record { a = z; b = s z; ◌+◌ = λ x y. x }\n",
                    "from t.C use N, z, s\n\npub record R : Type 0 where\n  pub a : N\n  pub b : N\n  infixl 6 ◌+◌\n  pub ◌+◌ : N → N → N\n\nabbrev pub r : R\nr = record { a = z; b = s z; ◌+◌ = λ x y. x }\n",
                    "from t.C use N, z, s\nfrom t.L use R, r\n\nabbrev pub q : R\nq = record r { a = s z }\n",
                    "from t.C use N, z, s\nfrom t.Mp use two\n\npub f : N → N\nf z = z\nf (s z) = z\nf (two n) = n\n",
                    "from t.C use N, z, ◌≡◌, rfl\nfrom t.L use W, w, n_d\n\nabbrev pub y : N\ny = w.f\n\npub e : y ≡ z\ne = rfl\n",
                    "from t.C use N, z, ◌≡◌, rfl\nfrom t.U use x, thm\n\npub again : x ≡ z\nagain = thm\n\npub again2 : x ≡ z\nagain2 = rfl\n",
                    "from t.C use N, z, ◌≡◌, rfl\nfrom t.U use x, thm\n\npub again : x ≡ z\nagain = thm\n\npub again2 : x ≡ z\nagain2 = rfl\n",
                    "from t.C use N, z, ◌≡◌, rfl\nfrom t.U use x, thm\n\npub again : x ≡ z\nagain = thm\n\npub again2 : x ≡ z\nagain2 = rfl\n",
                    "from t.C use N, z\nfrom t.L use E\n\nabbrev pub get : ⦃e : E⦄ → N\nget = z\n\npub get2 : ⦃e : E⦄ → N\nget2 = z\n",
                    "from t.C use N\nfrom t.M use get, get2\n\npub x : N\nx = get\n\npub y : N\ny = get2\n",
                    "from t.M use ",
                    "from t.M use ",
                    "from t.M use ",
                    "from t.M use ",
                    "from t.M use ",
                    "from t.M use ",
                    "from t.M use ",
                    "from t.M use a, ",
                    "from t.M use p\n\nthm : (n : ℕ) → p n ≡ n\nunfolding p\nthm n = rfl\n",
                    "from t.M use S\n\npub thm : (n : ℕ) → f n ≡ n\nthm n = search S\n",
                    "from t.M use S\n\npub thm : (n : ℕ) → f n ≡ n\nthm n = search S\n",
                    "from t.M use S\n\npub thm : (n : ℕ) → h (suc n) ≡ suc n\nthm n = rw S rfl\n",
                    "from t.M use T, top\n\npub data U : Type 0 where\n  top : U\n\npub k : T\nk = top\n",
                    "from t.M use U\n\n",
                    "from t.M use ℕ, zero, Box, box, ◌>>=◌\n\npub k : Box ℕ\nk = do\n  x ← box zero\n  box x\n",
                    "from t.M1 use a1\n\nabbrev pub a2 : ℕ → ℕ\na2 n = a1 n\n",
                    "from t.M2 use a2\n\npub thm : (n : ℕ) → a2 n ≡ suc n\nthm n = rfl\n",
                    "from t.Mid use a\nfrom t.M use ",
                    "from t.Mid2 use f\n\npub thm : (n : ℕ) → f n ≡ n\nunfolding f\nthm n = rfl\n",
                    "from t.Mid2 use f\n\npub thm : (n : ℕ) → f n ≡ n\nunfolding f\nthm n = rfl\n",
                    "H",
                    "H",
                    "M",
                    "M",
                    "M",
                    "pub data A : Type 0 where\n  a0 : A\n  z : A\n\npub data C : Type 0 where\n  c0 : C\n",
                    "pub data Bool : Type 0 where\n  true false : Bool\n\npub data P (b : Bool) : Type 0 where\n  p1 p2 : P b\n\n",
                    "pub data O : Type 0 where\n  o : O\n\nabbrev pub T : Type 0\nT = O\n",
                    "pub data Ok : ℕ → Type 0 where\n  ok : (n : ℕ) → Ok n\n",
                    "pub data U : Type 0 where\n  u : U\n\npub data T : Type 0 where\n  mk : U → T\n",
                    "pub f-id' : (n : ℕ) → f n ≡ n\nunfolding f\nf-id' n = rfl\n",
                    "pub mod Kid\nfrom Kid use *\nfrom t.C use N, z, D, get, ◌≡◌, rfl\n\nabbrev pub gx : N\ngx = get N\n\npub gthm : gx ≡ z\ngthm = rfl\n",
                    "R",
                    "R",
                    "rw lem rfl\n  where\n    lem : f n ≡ n\n    lem = f-id n\n",
                    "unfoldable abbrev pub ab : ℕ → ℕ\nunfolding f\nab n = f n\n",
                    "unfoldable pub gg : ℕ → ℕ\nunfolding f\ngg n = f n\n",
                    "use t.K as Q\nfrom t.M use ",
                    "use t.K as Q\nfrom t.M use ",
                    "use t.K as Q\nfrom t.M use ",
                    "use t.K\nfrom t.M use ",
                    &[
                    &[
                    &["from Prim.Native.String use String\n\nabbrev pub S : Type 0\nS = String\n"],
                    &["from t.M use ℕ, Naught\n\npub k : ℕ → ℕ\nk One = Naught\n"],
                    &["from t.M use ℕ, zero, Naught\n\npub k : ℕ → ℕ\nk Nuught = zero\n"],
                    &["use t.Mid as a\nfrom t.M use T, naught\n\npub k : (a : T) → T\nk _ = ?\n"],
                    &[NAT, "pattern abbrev pub Naught : ℕ\nNaught = zero\n"],
                    ],
                    ],
                    FDEF,
                    FDEF,
                    FNS,
                    FNS,
                    FNS,
                    HINTED,
                    HINTED,
                    HINTED,
                    LAWS_N,
                    let stay = whole
                    let whole = pieces.concat();
                    NAT,
                    NAT,
                    NAT,
                    NAT,
                    NAT,
                    NAT,
                    NAT,
                    NAT,
                    NAT,
                    NOTED,
                    PATH,
                    PATH,
                    PATH,
                    PATH,
                    PATH,
                    PATH,
                    SG,
                    stay.map(|line| format!("{line}\n")).collect()
                    THM,
                    USEB,
                    USEB,
                    USEB,
                    USEB,
                    USEB,
                    USEB,
                    USEB,
                    USEB,
                    USEB,
                    USEB,
                    USEB,
                    USEB,
                    USEB,
                    USED,
                    USED,
                    USED,
                    USED,
                    USED,
                    USED,
                    USED,
                    USED,
                    USED,
                    USED,
                    USED,
                    USED,
                    USED,
                    USEU,
                    USEU,
                    USEU,
                    USEU,
                    USEU,
                    USEU,
                    USEU,
                    USEU,
                    USEU,
                    USEU,
                    USEU,
                    USEU,
                    VC,
                "@antt-project.json",
                "@antt-project.json",
                "abbrev pub ◌>>=◌ : {A C : Type 0} → (A → Box C) → Box A → Box C\n◌>>=◌ k (box a) = k a\n",
                "abbrev pub ◌>>=◌ : {A C : Type 0} → Box A → (A → Box C) → Box C\n◌>>=◌ (box a) k = k a\n",
                "B",
                "B",
                "B",
                "B",
                "B",
                "B",
                "B",
                "B",
                "B",
                "B",
                "B",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "D",
                "from t.C use N, z, s, D\n\nabbrev pub n_d : D N\nn_d = record { value = z }\n\ninstance abbrev pub m_d : D N\nm_d = record { value = s z }\n",
                "from t.C use N, z, s, D\n\nabbrev pub T : Type 0\nT = N\n\ninstance abbrev pub t_d : D T\nt_d = record { value = z }\n\npub data O : Type 0 where\n  o : O\n\nabbrev pub T2 : Type 0\nT2 = N\n\ninstance abbrev pub t2_d : D T2\nt2_d = record { value = s z }\n",
                "from t.C use N, z, s, D\n\nabbrev pub T : Type 0\nT = N\n\ninstance abbrev pub t_d : D T\nt_d = record { value = z }\n\npub data O : Type 0 where\n  o : O\n\nabbrev pub T2 : Type 0\nT2 = O\n\ninstance abbrev pub t2_d : D T2\nt2_d = record { value = o }\n",
                "from t.C use N, z, s, D\n\ninstance abbrev pub k_d : D N\nk_d = record { value = z }\n",
                "from t.C use N, z, s, D\n\ninstance abbrev pub k_d : D N\nk_d = record { value = z }\n\ninstance abbrev pub k2_d : D N\nk2_d = record { value = s z }\n",
                "from t.C use N, z, s, D\n\ninstance abbrev pub n_d : D N\nn_d = record { value = z }\n\nabbrev pub m_d : D N\nm_d = record { value = s z }\n",
                "from t.C use N, z, s, D\n\npub record W : Type 0 where\n  pub f : {d : D N} → N\n\nabbrev pub w : W\nw = record { f = λ {d}. d.value }\n\ninstance abbrev pub n_d : D N\nn_d = record { value = z }\n",
                "from t.C use N, z, s, D\n\npub record W : Type 0 where\n  pub f : ⦃d : D N⦄ → N\n\nabbrev pub w : W\nw = record { f = λ ⦃d⦄. d.value }\n\ninstance abbrev pub n_d : D N\nn_d = record { value = z }\n",
                "from t.C use N, z, s, ◌≡◌, rfl\n\npub record R : Type 0 where\n  pub a : N\n  pub b : a ≡ a\n\nabbrev pub r : R\nr = record { a = z; b = rfl }\n",
                "from t.C use N, z, s, ◌≡◌, rfl\n\npub record R : Type 0 where\n  pub a : N\n  pub b : N\n\nabbrev pub r : R\nr = record { a = z; b = z }\n",
                "from t.C use N, z, s\n\npub record Q : Type 0 where\n  pub 0 : N\n  pub 1 as one : N\n  pub ok : N\n\nabbrev pub q : Q\nq = record { 0 = z; 1 = s z; ok = z }\n",
                "from t.C use N, z, s\n\npub record Q : Type 0 where\n  pub 0 : N\n  pub «07» as one : N\n  pub ok : N\n\nabbrev pub q : Q\nq = record { 0 = z; «07» = s z; ok = z }\n",
                "G",
                "G/Kid",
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
                "L",
                "L",
                "L",
                "L",
                "L",
                "L",
                "L",
                "L",
                "Ln",
                "Lo",
                "Lo",
                "Lp",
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
                "M/In",
                "M1",
                "M2",
                "Mid",
                "mod _ (n : ℕ) where\n  pub data B : Type 0 where\n    top : B\n\n  pub e : B\n  e = let x = top in x\n",
                "P",
                "P/K",
                "pub data N : Type 0 where\n  z : N\n  s : N → N\n  o : N\n\nabbrev pub T : Type 0\nT = N\n",
                "pub data NN : Type 0 where\n  z : NN\n  s : NN → NN\n  o : NN\n\nabbrev pub T : Type 0\nT = NN\n",
                "pub l1 : (n : ℕ) → Ok (p n)\nl1 n = ok (p n)\n\npub l2 : (n : ℕ) → Ok n\nl2 n = ok n\n",
                "pub l2 : (n : ℕ) → Ok n\nl2 n = ok n\n\npub l1 : (n : ℕ) → Ok (p n)\nl1 n = ok (p n)\n",
                "R",
                "S",
                "U",
                "U",
                "U",
                "U",
                "U",
                "U",
                "U",
                "U",
                "U",
                "U",
                "Un",
                "Uo",
                "Uo",
                "Up",
                "V",
                "V",
                "V",
                "X",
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
                &[
                &[
                &[
                &[
                &[
                &[
                &[
                &["-- more\n"],
                &["\"native-extensions\":[\"nat\"],"],
                &["\npub k : Type 0\n"],
                &["from package.t.M use D, S\n\npub t : D\nt = search S\n"],
                &["from Prim.Native.Nat use zero\n\npub k : Type 0\n"],
                &["from Prim.Native.Nat use ℕ, ◌+◌\n\npub k : ℕ\nk = 2 + 3\n"],
                &["from t.A use ℕ, zero, suc, p\npub from t.A use ℕ\n\n", OKS],
                &["from t.A use ℕ\nfrom t.B use Ok, l1, l2\n", SEARCHED],
                &["from t.B use ℕ, Ok, S\n\npub thm : (n : ℕ) → Ok n\nthm n = search S\n"],
                &["from t.B use ℕ, zero, Vc, v0, v1\n\npub k : Vc zero → ℕ\nk v0 = zero\n"],
                &["from t.B use ℕ, zero, Vc, v0, v1\n\npub k : Vc zero → ℕ\nk v0 = zero\n"],
                &["from t.B use ◌≡◌, rfl, k\n\npub same : k {0} ≡ k {1}\nsame = rfl\n"],
                &["from t.C use N, z, D, get\nfrom t.M use n_d\n\nabbrev pub x : N\nx = get N\n"],
                &["from t.C use N, z, s\n\npattern abbrev pub two : N → N\ntwo n = s (s n)\n"],
                &["from t.M use ", USED, "\nfrom t.Mid use a\n\n", SG, HINTED],
                &["from t.M use ", USED, "\nuse t.Em as a\n\n", SG, HINTED],
                &["from t.M use ", USED, "\nuse t.Em as a\n\n", SG, HINTED],
                &["from t.M use ", USED, "\nuse t.Em as a\n\n", SG, HINTED],
                &["from t.M use a, T, naught"],
                &["from t.M use a, T, naught"],
                &["from t.M use T, naught"],
                &["from t.M use W, up\n\npub k : W → W → W\nk d W.below = d\nk d (up n) = n\n"],
                &["from t.M use W\n\npub k : W → Type 0\nk = W.Below (λ _. W)\n"],
                &["from t.M use W\n\npub k : W → Type 0\nk = W.Below' (λ _. W)\n"],
                &["from t.M use ℕ as N\n\npub k : N\nk = N.suc N.zero\n"],
                &["from t.M use ℕ, T\n\npub k : T → T\nk zero = zero\n"],
                &["from t.M use ℕ, T\n\npub k : Type 0\nk = T\n\npub j : ℕ → ℕ\nj n = n\n"],
                &["from t.M use ℕ, zero, suc\n\npub k : ℕ → ℕ\nk zero = zero\nk (suc n) = n\n"],
                &["from t.M use ℕ\n\npub k : ℕ → ℕ\nk ℕ.zero = ℕ.zero\nk (ℕ.suc n) = n\n"],
                &["k = Prim.Native.Nat.ℕ\n"],
                &["k = Prim.Native.Nat.ℕ\n"],
                &["k = Unit -- Prim.Native.Nat.ℕ\n"],
                &["k = Unit -- Prim.Native.Nat.ℕ\n"],
                &["Naught : ℕ → ℕ\nNaught n = suc n"],
                &["Naught : ℕ\nNaught = zero"],
                &["pattern abbrev pub One : ℕ\nOne = suc zero\n"],
                &["pub data D : Type 0 where\n  d : D\n\npub ruleset S = (d)\n"],
                &["pub data Rel : Type 0 → Type 1 where\n  diag : Rel ⊥\n  other : Rel ⊥\n"],
                &["pub data T : Type 0 where\n  o : T\n", "  top : T\n"],
                &["pub data W : Type 0 where\n  Below : W\n  up : W → W\n"],
                &["pub data W : Type 0 where\n  below : W\n  up : W → W\n"],
                &["pub data W : Type 0 where\n  low : W\n  up : W → W\n"],
                &["pub from t.M use a, T, naught"],
                &["{\"name\":\"t\",\"mounts\":{\"X\":\"x\"}}"],
                &["{\"name\":\"t\"}"],
                &[],
                &[NAT, "pub data T : Type 0 where\n  t0 : T\n  t1 : ℕ → T\n"],
                &[NAT, PATH, FNS, "abbrev pub ab : ℕ → ℕ\nab n = f n\n"],
                &[NAT, PATH, FNS, "unfoldable pub gg : ℕ → ℕ\ngg n = f n\n"],
                &[USEB, "from t.B use f-id'\n\npub ruleset S = (f-id)\n"],
                (
                (
                (
                (
                (
                (
                (
                ("@x/Lib", &["pub data Q : Type 0 where\n  q : Q\n"]),
                ("B", &[NAT, PATH, FDEF, "\npub hh : ℕ\nhh = ?\n"]),
                ("B", &[NAT, PATH, FDEF, "\npub hh : ℕ\nhh = ?\n"]),
                ("B", &[NAT, PATH, FDEF, "\npub hh : ℕ\nhh = zero\n"]),
                ("D", &["from t.M use S\n\npub k : S\nk = \"abc\"\n"]),
                ("D", &["from t.X use ℕ\n\npub k : ℕ → ℕ\nk n = n\n"]),
                ("D", &[USEU, "from t.B use hh\n\npub k : ℕ\nk = hh\n"]),
                ("D", &[USEU, "from t.B use hh\n\npub k : ℕ\nk = hh\n"]),
                ("D", &[USEU, "from t.M use k\n\npub kk : ℕ\nkk = k\n"]),
                ("H", &["use t.K as Q\nfrom t.M use T, naught\n", HOLE]),
                ("H", &["use t.K as Q\nfrom t.M use T, naught\n", HOLE]),
                ("K", &["data W : Type 0 where\n  w : W\n"]),
                ("K", &["pub data W : Type 0 where\n  w : W\n"]),
                ("M", &[LAWS, LAWS_A]),
                ("M", &[LAWS, LAWS_A]),
                ("M", &[LAWS, LAWS_A]),
                ("M", &[LAWS, LAWS_A]),
                ("M", &[USEU, "from t.B use hh\n\npub k : ℕ\nk = hh\n"]),
                ("Mid", &["pub from t.M use a, T, naught\n"]),
                ("X", &[NAT]),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                .collect();
                .map(|(_, pieces)| {
                .unwrap_or_else(|| panic!("IN_ONE_FILE names no case: {name}"));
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
                edit: ("One", case.edit.1, case.edit.2),
                files: leak(vec![("One", leak(vec![text(modules.join("\n"))]))]),
                name: text(format!("one file: {name}")),
                NAT,
                PATH,
                two_libraries: false,
                })
            "@antt-project.json",
            "B",
            "B",
            "B",
            "B",
            "B",
            "B",
            "B",
            "B",
            "B",
            "B",
            "D",
            "G/Kid",
            "H",
            "H",
            "H",
            "H",
            "H",
            "L",
            "L",
            "L",
            "L",
            "L",
            "Ln",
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
            "M1",
            "S",
            "S",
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
            &["  a0 : A\n  z : A\n\npub data C : Type 0 where\n  c0 : C\n"],
            &["  a0 : A\n\npub data C : Type 0 where\n  c0 : C\n  z : C\n"],
            &["  pub a : ℕ\n  pub b : ℕ\n"],
            &["  pub b : ℕ\n  pub a : ℕ\n"],
            &["  suc : ℕ → ℕ\n  zero : ℕ\n"],
            &["  suc : ℕ → ℕ\n  zero : ℕ\n"],
            &["  zero : ℕ\n  suc : ℕ → ℕ\n"],
            &["  zero : ℕ\n  suc : ℕ → ℕ\n"],
            &["(a b : T) → P a (g b naught) → P (g a naught) (g b naught)"],
            &["(a b : T) → P a (g b naught) → P (g a naught) (g b naught)"],
            &["(c b : T) → P c (g b naught) → P (g c naught) (g b naught)"],
            &["(c b : T) → P c (g b naught) → P (g c naught) (g b naught)"],
            &[",\"mounts\":{\"dep\":\"dep\"}"],
            &["-- a comment\n\n\npub data N : Type 0"],
            &["\nabbrev pub h :"],
            &["\nabbrev pub N : T\nN = naught\n\nabbrev pub h :"],
            &["from t.M use ", USED, "\n"],
            &["from t.M use ", USED, "\n"],
            &["from t.M use ", USED, "\nuse t.Em as a\n"],
            &["from t.M use ", USED, "\nuse t.Em as a\n"],
            &["from t.M use N, T,"],
            &["from t.M use other as N, T,"],
            &["from t.M use T,"],
            &["Law g = (n : T) → g n z ≡ n\n", Z2],
            &["Law g = (n : T) → g n z ≡ n\n"],
            &["of_r\n"],
            &["of_r\n\nabbrev pub t : (b : Bool) → P (F.1 b false)\nt b = search (of_l, of_r)\n"],
            &["pub data N : Type 0"],
            &["pub data T : Type 0 where\n  mk : U → T\n"],
            &["pub data U : Type 0 where\n  z : U\n"],
            &["pub data U : Type 0 where\n  z : U\n"],
            &["pub data U : Type 0 where\n  zz : U\n"],
            &["pub data U : Type 0 where\n  zz : U\n"],
            &["pub f-id : (n : ℕ) → f n ≡ n\nunfolding f\n"],
            &["pub f-id : (n : ℕ) → f n ≡ n\nunfolding f\nf-id n = rfl\n"],
            &["pub f-id : (n : ℕ) → g n ≡ n\nunfolding g\n"],
            &["pub f-id : (n : ℕ) → n ≡ f n\nunfolding f\nf-id n = rfl\n"],
            &["pub h-id : (n : ℕ) → f n ≡ h n\nunfolding f h\n"],
            &["pub h-id : (n : ℕ) → f n ≡ h n\nunfolding f h\n"],
            &["pub h-id : (n : ℕ) → h n ≡ n\nunfolding h\n"],
            &["pub h-id : (n : ℕ) → h n ≡ n\nunfolding h\n"],
            &["pub pos-suc : (n : ℕ) → Pos (suc (suc n))\npos-suc n = pos (suc n)\n"],
            &["pub pos-suc : (n : ℕ) → Pos (suc n)\npos-suc n = pos n\n"],
            &["pub record E : Type 0 where\n  pub v : N\n"],
            &["pub record E : Type 0 where\n"],
            &["pub record T : Type 0 where\n  pub mk : U\n"],
            &["top : ℕ → ℕ\ntop n = suc n"],
            &["top : ℕ\ntop = zero"],
            &["unfoldable abbrev pub ab : ℕ → ℕ\nunfolding f g\nab n = f (g n)\n"],
            &["unfoldable abbrev pub ab : ℕ → ℕ\nunfolding f\nab n = f n\n"],
            &["unfoldable pub g : ℕ → ℕ\n"],
            &["unfoldable pub g : ℕ → ℕ\nunfolding f\n"],
            &["unfoldable pub gg : ℕ → ℕ\n"],
            &["unfoldable pub gg : ℕ → ℕ\n"],
            &["unfoldable pub gg : ℕ → ℕ\nunfolding f\n"],
            &["unfoldable pub gg : ℕ → ℕ\nunfolding f\n"],
            &["use t.K as Q\nfrom t.M use T,"],
            &[],
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            ("@dep/Lib", &["pub mod Y\n"]),
            ("@dep/Y", &["pub data Y : Type 0 where\n  y0 : Y\n"]),
            ("A", &[NAT, P_SUC]),
            ("A", &[NAT, P_SUC]),
            ("A", &[NAT, P_SUC]),
            ("B", &["from t.A use ℕ, zero, suc, p\n\n", OKS]),
            ("B", &["pub mod Kid\n\n", NAT, PATH, FDEF]),
            ("B", &[NAT, P_ID, OKS]),
            ("B", &[NAT, P_ID, VC]),
            ("B", &[NAT, P_SUC, OKS, "\npub ruleset S = (l1, l2)\n"]),
            ("B", &[NAT, P_SUC, OKS]),
            ("B", &[NAT, P_SUC, OKS]),
            ("B", &[NAT, P_SUC, OKS]),
            ("B", &[NAT, P_SUC, OKS]),
            ("B", &[NAT, P_SUC, VC]),
            ("B", &[NAT, PATH, "abbrev pub ab : ℕ → ℕ\nab n = n\n"]),
            ("B", &[NAT, PATH, "abbrev pub ab : ℕ → ℕ\nab n = n\n"]),
            ("B", &[NAT, PATH, "pub k {h ≥ 1} : ℕ\nk = zero\n"]),
            ("B", &[NAT, PATH, "unfoldable pub ab : ℕ → ℕ\nab n = n\n"]),
            ("B", &[NAT, PATH, FDEF, "\n", BLK]),
            ("B", &[NAT, PATH, FDEF, "\n", REC]),
            ("B", &[NAT, PATH, FDEF, "\n", REC]),
            ("B", &[NAT, PATH, FDEF, "\n", REC]),
            ("B", &[NAT, PATH, FDEF]),
            ("B", &[NAT, PATH, FDEF]),
            ("B", &[NAT, PATH, FDEF]),
            ("B", &[NAT, PATH, FDEF]),
            ("B", &[NAT, PATH, FDEF]),
            ("B", &[NAT, PATH, FDEF]),
            ("B", &[NAT, PATH, FDEF]),
            ("B", &[NAT, PATH, FNS, "abbrev pub ab : ℕ → ℕ\nab n = n\n"]),
            ("B", &[NAT, PATH, FNS, "pub unfolding K = (f, g)\n"]),
            ("B", &[NAT, PATH, FNS, OLD_L]),
            ("B", &[NAT, PATH, FNS, POS]),
            ("B", &[NAT, PATH, FNS, POS]),
            ("B", &[NAT, PATH, FNS]),
            ("B", &[NAT, PATH, FNS]),
            ("B", &[NAT, PATH, FNS]),
            ("B", &[NAT, PATH, FNS]),
            ("B", &[NAT, PATH, FNS]),
            ("B", &[NAT, PATH, FNS]),
            ("B", &[NAT, PATH, FNS]),
            ("B", &[NAT, PATH, FNS]),
            ("B", &[NAT, PATH, FNS]),
            ("B", &[NAT, PATH, FNS]),
            ("B", &[NAT, PATH, FNS]),
            ("B", &[NAT, PATH, FNS]),
            ("B", &[NAT, PATH, FNS]),
            ("B", &[NAT, PATH, FNS]),
            ("B", &[NAT, PATH, FNS]),
            ("B", &[NAT, PATH, P_ID, RW]),
            ("B", &[NAT, PATH, P_SUC, SIDE]),
            ("B", &[SHARED]),
            ("B/Kid", &["unfoldable pub from t.B use f\n"]),
            ("C", &[CLASS]),
            ("C", &[CLASS]),
            ("C", &[CLASS]),
            ("C", &[CLASS]),
            ("C", &[CLASS]),
            ("C", &[CLASS]),
            ("C", &[CLASS]),
            ("C", &[CLASS]),
            ("C", &[CLASS]),
            ("C", &[CLASS]),
            ("C", &[CLASS]),
            ("C", &[CLASS]),
            ("C", &[CLASS]),
            ("C", &[CLASS]),
            ("C", &[CLASS]),
            ("C", &[CLASS]),
            ("D", &["from dep.Y use Y\n\npub k : Y → Y\nk y = y\n"]),
            ("D", &["from t.B use Bool, false, P, F, of_l, of_r\n"]),
            ("D", &["from t.B use T, z\n\npub k : T\nk = z\n"]),
            ("D", &["from t.B use ℕ, Ok, l1, l2\n", SEARCHED]),
            ("D", &["from t.B use ℕ, Ok, l1, l2\n", SEARCHED]),
            ("D", &["from t.B use ℕ, Ok, l1, l2\n", SEARCHED]),
            ("D", &["from t.B use ℕ, Ok, l1, l2\n", SEARCHED]),
            ("D", &["from t.B use ℕ, Ok, l1, l2\n", SEARCHED]),
            ("D", &["from t.M use A, C\n\npub k : A\nk = A.z\n"]),
            ("D", &["from t.M use Rel\n\npub k : Rel ⊥\nk = Rel.diag\n"]),
            ("D", &["from t.M use T, U, u\n\npub k : U → T\nk = T.mk\n"]),
            ("D", &["from t.M use T\n\npub k : T → T\nk top = top\n"]),
            ("D", &["from t.M use T\n\npub k : T → T\nk zero = zero\n"]),
            ("D", &["from t.M use ℕ, a\n\npub k : ℕ\nk = t.M.b\n"]),
            ("D", &["from t.M use ℕ, a\n\npub k : ℕ\nk = t.M.b\n"]),
            ("D", &["from t.M use ℕ\n\npub k : ℕ → ℕ\nk n = n\n"]),
            ("D", &["from t.M use ℕ\n\npub k : ℕ → ℕ\nk n = n\n"]),
            ("D", &["from t.M use ℕ\n\npub k : ℕ → ℕ\nk top = top\n"]),
            ("D", &["from t.M use ℕ\n\npub k : ℕ\nk = 3\n"]),
            ("D", &["from t.M use ℕ\n\npub k : ℕ\nk = 3\n"]),
            ("D", &["from t.M use ℕ\n\npub k : ℕ\nk = ℕ.suc ℕ.zero\n"]),
            ("D", &["from t.M use ℕ\n\npub k : ℕ\nk = ℕ.zero\n"]),
            ("D", &["from t.M use ℕ\n\npub k : ℕ\nk = ℕ.zero\n"]),
            ("D", &["from t.M.In use ℕ\n\npub k : ℕ → ℕ\nk n = n\n"]),
            ("D", &["from t.Mid use ℕ\n\npub k : ℕ\nk = 2\n"]),
            ("D", &["from t.Mid use ℕ\n\npub k : ℕ\nk = ℕ.zero\n"]),
            ("D", &["use t.M\n\npub k : M.ℕ → M.ℕ\nk top = M.zero\n"]),
            ("D", &["use t.M\n\npub k : M.ℕ → M.ℕ\nk top = M.zero\n"]),
            ("D", &["use t.M\n\npub k : M.ℕ → M.ℕ\nk top = M.zero\n"]),
            ("D", &["use t.M\n\npub k : M.ℕ\nk = M.ℕ.zero\n"]),
            ("D", &[USEB, "from t.B use L\n", BY_L, "x : ℕ\nx = L\n"]),
            ("D", &[USEB, "from t.M use L\n", BY_L]),
            ("D", &[USEB, "from t.M use S\n", THM, "rw S rfl\n"]),
            ("D", &[USEB, "from t.M use S\n", THM, "simp S rfl\n"]),
            ("D", &[USEB, "from t.M use S\n", THM, "simp S rfl\n"]),
            ("D", &[USEB, "from t.M use S\n", THM, "simp S rfl\n"]),
            ("D", &[USEB, "from t.M use S\n", THM, "simp S rfl\n"]),
            ("D", &[USEB, "from t.M use S\n", THM, "simp S rfl\n"]),
            ("D", &[USEB, "from t.M use S\n", THM, "simp S rfl\n"]),
            ("D", &[USEB, "from t.M use S\n", THM, "simp S rfl\n"]),
            ("D", &[USEB, "from t.M use S\n", THM, "simp S rfl\n"]),
            ("D", &[USEB, THM, "cc (f-id n)\n"]),
            ("D", &[USEB, THM, "simp (h-id, f-id) rfl\n"]),
            ("D", &[USEU, "from t.B use R\n\npub k : R → ℕ\nk r = r.a\n"]),
            ("D", &[USEU, GG_THM]),
            ("D", &[USEU, GG_THM]),
            ("D", &[USEU, GG_THM]),
            ("Em", &[EM]),
            ("Em", &[EM]),
            ("Em", &[EM]),
            ("Em", &[EM]),
            ("Em", &[EM]),
            ("Em", &[EM]),
            ("Em", &[EM]),
            ("H", &["from t.M use ", USED, "\n", NOTED]),
            ("H", &["from t.M use ", USED, "\n", NOTED]),
            ("H", &["from t.M use ", USED, "\n", NOTED]),
            ("H", &["from t.M use ", USED, "\n", NOTED]),
            ("H", &["from t.M use ", USED, "\n", NOTED]),
            ("H", &["from t.M use ", USED, "\n", NOTED]),
            ("H", &["from t.M use ", USED, "\n", NOTED]),
            ("H", &["from t.M use ", USED, "\n", NOTED]),
            ("H", &["from t.M use ", USED, "\n\n", SG, HINTED]),
            ("H", &["from t.M use ", USED, "\n\n", SG, HINTED]),
            ("H", &["from t.M use ", USED, "\n\n", SG, HINTED]),
            ("H", &["from t.M use ", USED, "\n\n", SG, HINTED]),
            ("H", &["from t.M use ", USED, "\nfrom t.M3 use U\n", NOTED]),
            ("H", &["from t.M use a, ", USED, "\n\n", SG, HINTED]),
            ("H", &["from t.M use N as Q, ", USED, "\n", NOTED]),
            ("H", &["from t.M use N, ", USED, "\n", NOTED]),
            ("H", &["from t.M use N, ", USED, "\n", NOTED]),
            ("H", &["from t.M use N, ", USED, "\n", NOTED]),
            ("H", &["from t.M use T\n\npub k : T → T\nk zero = zero\n"]),
            ("H", &["from t.M.Kid use ", USED, "\n", NOTED]),
            ("H", &["from t.Mid use ", USED, "\n", NOTED]),
            ("H", &["use t.M as A\nfrom t.M use ", USED, "\n", NOTED]),
            ("H", &["use t.M as Q\nfrom t.M use ", USED, "\n", NOTED]),
            ("H", &["use t.M as Q\nfrom t.M use ", USED, "\n", NOTED]),
            ("H", &["use t.M\nfrom t.M use ", USED, "\n", NOTED]),
            ("K", &["data W : Type 0 where\n  w : W\n"]),
            ("K", &["data W : Type 0 where\n  w : W\n"]),
            ("K", &["from t.M use T, naught\n\nk0 : T\nk0 = naught\n"]),
            ("K", &["pub data W : Type 0 where\n  w : W\n"]),
            ("K", &["pub data W : Type 0 where\n  w : W\n"]),
            ("L", &["from t.C use N, z\n\nabbrev pub zz : N\nzz = z\n"]),
            ("L", &["from t.C use N\n\npub record E : Type 0 where\n"]),
            ("M", &["from t.B use K\n\npub unfolding L = K\n"]),
            ("M", &["from t.B use ok, l1\n\npub ruleset S = (l1, ok)\n"]),
            ("M", &["from t.B use ok\n\npub ruleset S = (ok)\n"]),
            ("M", &["from t.C use D, N\npub from t.L use n_d, m_d\n"]),
            ("M", &["from t.C use D, N\npub from t.L use n_d, m_d\n"]),
            ("M", &["from t.M2 use T\n\npub ruleset S = (T)\n"]),
            ("M", &["pub mod In\n"]),
            ("M", &["pub mod Kid\n\n", LAWS_N, Z2]),
            ("M", &[LAWS, LAWS_A]),
            ("M", &[LAWS, LAWS_A]),
            ("M", &[LAWS, LAWS_A]),
            ("M", &[LAWS, LAWS_A]),
            ("M", &[LAWS, LAWS_A]),
            ("M", &[LAWS, LAWS_A]),
            ("M", &[LAWS, LAWS_A]),
            ("M", &[LAWS, LAWS_A]),
            ("M", &[LAWS, LAWS_A]),
            ("M", &[LAWS, LAWS_A]),
            ("M", &[LAWS, LAWS_A]),
            ("M", &[LAWS, LAWS_A]),
            ("M", &[LAWS, LAWS_A]),
            ("M", &[LAWS, LAWS_A]),
            ("M", &[LAWS, LAWS_A]),
            ("M", &[LAWS, LAWS_A]),
            ("M", &[LAWS, LAWS_A]),
            ("M", &[LAWS, LAWS_A]),
            ("M", &[LAWS, LAWS_A]),
            ("M", &[LAWS, LAWS_A]),
            ("M", &[LAWS, Z2, "\nabbrev pub other : T\nother = naught\n"]),
            ("M", &[LAWS, Z2]),
            ("M", &[LAWS, Z2]),
            ("M", &[LAWS, Z2]),
            ("M", &[LAWS, Z2]),
            ("M", &[LAWS, Z2]),
            ("M", &[LAWS, Z2]),
            ("M", &[LAWS, Z2]),
            ("M", &[LAWS, Z2]),
            ("M", &[LAWS, Z2]),
            ("M", &[LAWS, Z2]),
            ("M", &[LAWS, Z2]),
            ("M", &[LAWS, Z2]),
            ("M", &[LAWS, Z2]),
            ("M", &[LAWS, Z2]),
            ("M", &[LAWS, Z2]),
            ("M", &[LAWS, Z2]),
            ("M", &[LAWS]),
            ("M", &[LAWS]),
            ("M", &[NAT, "abbrev pub T : Type 0\nT = ℕ\n"]),
            ("M", &[NAT, "abbrev pub T : Type 0\nT = ℕ\n"]),
            ("M", &[NAT, "abbrev pub top : ℕ\ntop = zero\n"]),
            ("M", &[NAT, "pattern abbrev pub tip : ℕ\ntip = zero\n"]),
            ("M", &[NAT, "pattern abbrev pub top : ℕ\ntop = zero\n"]),
            ("M", &[NAT, "pub data T : Type 0 where\n  top : T\n"]),
            ("M", &[NAT, MON]),
            ("M", &[NAT]),
            ("M", &[NAT]),
            ("M", &[NAT]),
            ("M", &[NAT]),
            ("M", &[NAT]),
            ("M", &[NAT]),
            ("M", &[NAT]),
            ("M", &[NAT]),
            ("M", &[NAT]),
            ("M", &[NAT]),
            ("M", &[NAT]),
            ("M", &[NAT]),
            ("M", &[NAT]),
            ("M", &[NAT]),
            ("M", &[USEB, "\npub ruleset S = (f-g, g-id)\n"]),
            ("M", &[USEB, "\npub ruleset S = (f-id)\n"]),
            ("M", &[USEB, "\npub ruleset S = (f-id)\n"]),
            ("M", &[USEB, "\npub ruleset S = (f-id, f-g)\n"]),
            ("M", &[USEB, "\npub ruleset S = (f-id, f-g, g-id)\n"]),
            ("M", &[USEB, "\npub ruleset S = (f-id, g-id)\n"]),
            ("M", &[USEB, "\npub ruleset S = (f-id, g-id)\n"]),
            ("M", &[USEB, "\npub ruleset S = (f-id, g-id)\n"]),
            ("M", &[USEB, "\npub ruleset S = (h-id, f-id)\n"]),
            ("M", &[USEU, "pub mod In\n\np : ℕ → ℕ\np n = n\n"]),
            ("M", &[Z2]),
            ("M/In", &[NAT]),
            ("M/Kid", &["from t.M use N, z\n\n", LAWS_OVER_N]),
            ("M1", &[USEU, G_OVER_F]),
            ("M1", &[USEU, G_OVER_F]),
            ("M1", &[USEU, G_OVER_F]),
            ("M2", &[USEB, "\npub ruleset T = (f-id, g-id)\n"]),
            ("M2", &[USEU, GG_OVER_G]),
            ("M2", &[USEU, GG_OVER_G]),
            ("M2", &[USEU, GG_OVER_G]),
            ("M3", &["from t.M use T, naught\n", LAWS_A]),
            ("M3", &["pub data U : Type 0 where\n  z : U\n"]),
            ("Mid", &["pub from t.M use ", USED, "\n"]),
            ("Mid", &["pub from t.M use a\n"]),
            ("Mid", &["pub from t.M use a\n"]),
            ("Mid", &["pub from t.M use ℕ\n"]),
            ("Mid", &["pub from t.M use ℕ\n"]),
            ("Mid1", &["unfoldable pub from t.B use f\n"]),
            ("Mid1", &["unfoldable pub from t.B use f\n"]),
            ("Mid2", &["unfoldable pub from t.Mid1 use f\n"]),
            ("Mid2", &["unfoldable pub from t.Mid1 use f\n"]),
            ("Mp", &["pub from t.Lp use two\n"]),
            ("S", &["from t.M use ", USED, "\n\n", SG]),
            (one, under)
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            )],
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
            edit: (
            edit: (
            edit: (
            edit: (
            edit: (
            edit: (
            edit: (
            edit: (
            edit: (
            edit: ("B", &["hh = ?\n"], &["hh = zero\n"]),
            edit: ("B", &["hh = ?\n"], &["hh = zero\n"]),
            edit: ("B", &["hh = zero\n"], &["hh = ?\n"]),
            edit: ("K", &["data W"], &["pub data W"]),
            edit: ("K", &["pub data W"], &["data W"]),
            edit: ("M", &["S = String\n"], &["S = String → String\n"]),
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
            files: &[(
            files: &[("D", &["\npub k : Type 0\nk = Prim.Native.Nat.ℕ\n"])],
            files: &[("D", &["pub k : Type 0\nk = Prim.Native.Nat.ℕ\n"])],
            files: &[("D", &["pub k : Type 0\nk = Unit -- Prim.Native.Nat.ℕ\n"])],
            flags: &["--allow-holes"],
            flags: &["--allow-holes"],
            flags: &["--allow-holes"],
            flags: &["--allow-holes"],
            flags: &["--allow-holes"],
            flags: &["--allow-holes"],
            flags: &["--allow-holes"],
            flags: &[],
            flags: &[],
            flags: &[],
            flags: &[],
            flags: &[],
            flags: &[],
            let (case, under) = (all().find(|(case, _)| case.name == *name))
            let modules: Vec<String> = (case.files.iter())
            let one = Case {
            name: "a hole comes in another module (--allow-holes)",
            name: "a hole of another module is filled (--allow-holes)",
            name: "a hole two modules down is filled (--allow-holes)",
            name: "a hole's context shows a variable that the clause binds as _, under a qualifier of its hint's name whose module shows nothing, and comes to show an item",
            name: "a hole's context: the header comes to bring an item of the hint's name",
            name: "a hole's context: the item of the hint's name is passed on by a module between, which passes it on no longer",
            name: "a hole's context: turned round",
            name: "a library comes into the list of dependencies that is spelled like a module at the top of this library",
            name: "a module from which the reader takes a pattern name gains one that an unused variable is spelled like",
            name: "a pattern name near which an unused variable is spelled comes to take an argument",
            name: "a quoted text at a type that another module names, which comes to name another",
            name: "a use line comes for the module that a path names already",
            name: "the path into the extension's module goes into a comment",
            name: "the project file's key for native extensions goes",
            name: "turned round it comes out of the comment",
            project: None,
            project: None,
            project: None,
            project: None,
            project: None,
            project: None,
            project: None,
            project: None,
            project: Some("{\"native-extensions\":[\"nat\",\"char\",\"string\"],\"name\":\"t\"}"),
            project: Some("{\"native-extensions\":[\"nat\"],\"name\":\"t\"}"),
            project: Some("{\"native-extensions\":[\"nat\"],\"name\":\"t\"}"),
            project: Some("{\"native-extensions\":[\"nat\"],\"name\":\"t\"}"),
            project: Some("{\"native-extensions\":[\"nat\"],\"name\":\"t\"}"),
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
            };
        "ANTT_ONE_FILE_CASES",
        "feature-edits-one-file",
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        )],
        .chain(UNDER.iter().map(|(case, under)| (case, under)))
        .collect();
        .map(|case| (case, &Under::PLAIN))
        .map(|name| {
        // (What is `abbrev pub` over the type stands in a module below `M`. In `M` itself it would be refused once the type is private: that rule leaves the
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
        Box::leak(all.into_boxed_slice())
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
        edit: (
        edit: (
        edit: ("A", &["p n = suc n\n"], &["p n = n\n"]),
        edit: ("A", &["p n = suc n\n"], &["p n = n\n"]),
        edit: ("A", &["p n = suc n\n"], &["p n = n\n"]),
        edit: ("B", &["  pub b : ℕ\n"], &["  b : ℕ\n"]),
        edit: ("B", &["  pub b : ℕ\n"], &["  pub b : ℕ\n  pub c : ℕ\n"]),
        edit: ("B", &["ab n = f n\n"], &["ab n = g n\n"]),
        edit: ("B", &["abbrev pub ab"], &["pub ab"]),
        edit: ("B", &["abbrev pub ab"], &["unfoldable pub ab"]),
        edit: ("B", &["f n = n\n"], &["f n = suc n\n"]),
        edit: ("B", &["f n = n\n"], &["f n = suc n\n"]),
        edit: ("B", &["f n = n\n"], &["f n = suc n\n"]),
        edit: ("B", &["K = (f, g)"], &["K = g"]),
        edit: ("B", &["mod _ (k : ℕ) where"], &["mod _ (k j : ℕ) where"]),
        edit: ("B", &["p n = n\n"], &["p n = suc n\n"]),
        edit: ("B", &["p n = n\n"], &["p n = suc n\n"]),
        edit: ("B", &["p n = n\n"], &["p n = suc n\n"]),
        edit: ("B", &["p n = suc n\n"], &["p n = n\n"]),
        edit: ("B", &["p n = suc n\n"], &["p n = n\n"]),
        edit: ("B", &["p n = suc n\n"], &["p n = n\n"]),
        edit: ("B", &["p n = suc n\n"], &["p n = n\n"]),
        edit: ("B", &["pub data ℕ"], &["-- a comment\n\n\npub data ℕ"]),
        edit: ("B", &["pub data ℕ"], &["-- a comment\n\n\npub data ℕ"]),
        edit: ("B", &["T = N\n"], &["T = U\n"]),
        edit: ("B", &["unfoldable pub ab"], &["abbrev pub ab"]),
        edit: ("B", &["unfoldable pub f : ℕ → ℕ"], &["pub f : ℕ → ℕ"]),
        edit: ("B", &["unfoldable pub f"], &["pub f"]),
        edit: ("B", &["unfoldable pub f"], &["pub f"]),
        edit: ("B", &["{h ≥ 1}"], &["{h}"]),
        edit: ("B", &["{X : Type 0} → X → X"], &["{Y : Type 0} → Y → Y"]),
        edit: ("B", &["→ Ok n\n"], &["→ Ok (suc n)\n"]),
        edit: ("B", &[OLD_L], &["pub unfolding L = f\n"]),
        edit: ("D", &["from t.M use U\n"], &["from t.M use U, z\n"]),
        edit: ("Em", &["x : Type 1"], &["pub x : Type 1"]),
        edit: ("H", &["\nabbrev pub h :"], &[LAWS_A, "\nabbrev pub h :"]),
        edit: ("H", &["from t.M use a, T,"], &["from t.M use a as c, T,"]),
        edit: ("H", &["from t.M use a, T,"], &["from t.M use T,"]),
        edit: ("H", &["from t.M use N, T,"], &["from t.M use T,"]),
        edit: ("H", &["from t.M use T"], &["from t.M use ℕ, T"]),
        edit: ("H", &["from t.M use T,"], &["from t.M use a, T,"]),
        edit: ("H", &["from t.M use T,"], &["from t.M use a, T,"]),
        edit: ("H", &["from t.M use T,"], &["from t.M use N as Q, T,"]),
        edit: ("H", &["from t.M use T,"], &["from t.M use N, T,"]),
        edit: ("H", &["from t.M use T,"], &["from t.M use N, T,"]),
        edit: ("H", &["from t.M use T,"], &["from t.M use naught as a, T,"]),
        edit: ("H", &["from t.M use T,"], &["from t.M use U, T,"]),
        edit: ("H", &["from t.M use T,"], &["use t.M\nfrom t.M use T,"]),
        edit: ("H", &["from t.M use ℕ, T"], &["from t.M use T"]),
        edit: ("H", &["N as Q"], &["N as R"]),
        edit: ("H", &["use t.Em as a"], &["use t.Em as c"]),
        edit: ("H", &["use t.Em as a\n"], &[]),
        edit: ("H", &["use t.M as A"], &["use t.M as C"]),
        edit: ("H", &["use t.M\nfrom t.M use T,"], &["from t.M use T,"]),
        edit: ("K", &["data W"], &["pub data W"]),
        edit: ("K", &["data W"], &["pub data W"]),
        edit: ("K", &["k0 : T\n"], &["pub k0 : T\n"]),
        edit: ("K", &["pub data W"], &["data W"]),
        edit: ("L", &["abbrev pub m_d"], &["instance abbrev pub m_d"]),
        edit: ("L", &["abbrev pub m_d"], &["instance abbrev pub m_d"]),
        edit: ("L", &["abbrev pub zz : N"], &["pattern abbrev pub zz : N"]),
        edit: ("L", &["instance abbrev pub o_d"], &["abbrev pub o_d"]),
        edit: ("Lib", &["pub mod M\n"], &["mod M\n"]),
        edit: ("Lib", &["pub mod M\n"], &[]),
        edit: ("Lo", &["  pub b : N"], &["  b : N"]),
        edit: ("Lo", &["infixl 6 ◌+◌"], &["infixr 6 ◌+◌"]),
        edit: ("Lp", &["pattern abbrev pub two"], &["abbrev pub two"]),
        edit: ("M", &["  Below : W\n"], &["  low : W\n"]),
        edit: ("M", &["  below : W\n"], &["  low : W\n"]),
        edit: ("M", &["  diag : Rel ⊥\n"], &["  dg : Rel ⊥\n"]),
        edit: ("M", &["  low : W\n"], &["  Below : W\n"]),
        edit: ("M", &["  suc : ℕ → ℕ\n"], &["  suc : ℕ → ℕ → ℕ\n"]),
        edit: ("M", &["  suc : ℕ → ℕ\n"], &["  suc : ℕ → ℕ → ℕ\n"]),
        edit: ("M", &["  suc : ℕ → ℕ\n"], &["  suc : ℕ → ℕ\n  below : ℕ\n"]),
        edit: ("M", &["  suc : ℕ → ℕ\n"], &["  suc : ℕ → ℕ\n  top : ℕ\n"]),
        edit: ("M", &["  suc : ℕ → ℕ\n"], &["  suc : ℕ → ℕ\n  top : ℕ\n"]),
        edit: ("M", &["  suc : ℕ → ℕ\n"], &["  suc : ℕ → ℕ\n  top : ℕ\n"]),
        edit: ("M", &["  suc : ℕ → ℕ\n"], &["  suc : ℕ → ℕ\n  top : ℕ\n"]),
        edit: ("M", &["  suc : ℕ → ℕ\n"], &["  suc : ℕ → ℕ\n  top : ℕ\n"]),
        edit: ("M", &["  t1 : ℕ → T\n"], &["  t2 : ℕ → T\n"]),
        edit: ("M", &["  top : T\n"], &["  tip : T\n"]),
        edit: ("M", &["  top : T\n"], &["\npub top : T\ntop = o\n"]),
        edit: ("M", &["  zero : ℕ\n"], &["  zer0 : ℕ\n"]),
        edit: ("M", &["  zero : ℕ\n"], &["  zer0 : ℕ\n"]),
        edit: ("M", &["  zero : ℕ\n"], &["  zer0 : ℕ\n"]),
        edit: ("M", &["(f-g, g-id)"], &["(← f-g, g-id)"]),
        edit: ("M", &["(f-id)"], &["(f-g, f-id)"]),
        edit: ("M", &["(f-id)"], &["(f-id', f-id)"]),
        edit: ("M", &["(f-id)"], &["(g-id)"]),
        edit: ("M", &["(f-id, f-g)"], &["(f-g, f-id)"]),
        edit: ("M", &["(f-id, f-g, g-id)"], &["(f-g, f-id, g-id)"]),
        edit: ("M", &["(f-id, g-id)"], &["(g-id)"]),
        edit: ("M", &["(f-id, g-id)"], &["(g-id)"]),
        edit: ("M", &["(k-id, pos-suc)"], &["(k-id)"]),
        edit: ("M", &["(l1, ok)"], &["(l1)"]),
        edit: ("M", &["abbrev pub b : ℕ\nb = zero\n"], &[]),
        edit: ("M", &["abbrev pub b"], &["abbrev b"]),
        edit: ("M", &["abbrev pub top"], &["pattern abbrev pub top"]),
        edit: ("M", &["p n = n\n"], &["p n = suc n\n"]),
        edit: ("M", &["pub data N : Type 0"], &["data N : Type 0"]),
        edit: ("M", &["pub mod In\n"], &["mod In\n"]),
        edit: ("M", &["pub ruleset S"], &["-- a comment\npub ruleset S"]),
        edit: ("M", &["T = O\n"], &["T = ℕ\n"]),
        edit: ("M", &["tip : ℕ\ntip ="], &["top : ℕ\ntop ="]),
        edit: ("M", &[Z2], &[]),
        edit: ("M1", &["abbrev pub a1"], &["pub a1"]),
        edit: ("M2", &["(f-id, g-id)"], &["(g-id)"]),
        edit: ("M3", &["  z : U\n"], &["  zz : U\n"]),
        edit: ("Mid", &["pub from t.M use a"], &["from t.M use a"]),
        edit: ("Mid", &["pub from t.M use a"], &["pub from t.M3 use a"]),
        edit: ("Mid", &["pub from t.M use T,"], &["pub from t.M use N, T,"]),
        edit: ("Mid1", &["unfoldable pub from"], &["pub from"]),
        edit: ("Mid2", &["unfoldable pub from"], &["pub from"]),
        edit: ("P", &["instance abbrev pr"], &["instance pr"]),
        edit: ("U", &["from t.M use n_d"], &["from t.M use n_d, m_d"]),
        edit: ("X", &["pub t : D\n"], &["-- a comment\npub t : D\n"]),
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
        files: &[(
        laid.iter().map(|(case, under)| (case, *under)),
        name: "a child module passes its parent's definition on with the right to unfold it, and the parent takes the mark off",
        name: "a child module unfolds its parent's private definition, which changes",
        name: "a child's pub signature looks up its parent's private instance, which becomes abstract",
        name: "a clause's variable at a data type of another module, which gains a constructor of that name",
        name: "a clause's variable at an abbreviation of another module, which comes to stand for a type with such a constructor",
        name: "a clause's variable is spelled like a definition of another module, which comes to be a pattern",
        name: "a constructor comes with the spelling of a derived definition",
        name: "a constructor moves from one data type to the other",
        name: "a constructor that a note prints behind a qualifier, and a second data type comes with a constructor of that name",
        name: "a constructor that the reader never writes gets another name",
        name: "a declaration stands above the noted one, and the header comes to bring the type",
        name: "a definition of a block with a parameter, and the block gains a parameter",
        name: "a definition that is unfolded by a line changes its clause",
        name: "a definition with a line becomes a bundle",
        name: "a dependency leaves the project file's list",
        name: "a do block, and the bind that the header brings takes its arguments the other way round",
        name: "a field loses pub, and the reader makes a value",
        name: "a field's argument moves out of its brackets",
        name: "a glob brings a second instance",
        name: "a lemma comes into a set and fits first",
        name: "a lemma leaves a set by which another module's simp closes its goal",
        name: "a lemma of a set is turned round",
        name: "a lemma that a set holds and that fitted nowhere comes to fit first",
        name: "a made-up name under a qualifier of its hint's name, whose module comes to show an item",
        name: "a made-up name whose hint stands in another module, where the binder gets another name",
        name: "a made-up name: a declaration stands above the noted one, and the qualifier comes",
        name: "a made-up name: an item of the hint's name comes in the noted file",
        name: "a made-up name: another item comes under the hint's name",
        name: "a made-up name: the header brings an item of the hint's name through a module between, which passes it on no longer",
        name: "a made-up name: the header comes to bring an item of the hint's name",
        name: "a made-up name: the item comes under another name instead",
        name: "a made-up name: the qualifier comes",
        name: "a made-up name: the qualifier gets another name",
        name: "a made-up name: the qualifier of its hint's name goes",
        name: "a module below another, whose line for it loses pub",
        name: "a module passes two on, and the second takes the mark",
        name: "a name leaves a bundle of a bundle that another module unfolds",
        name: "a name on an unfolding line is idle while it is an abbreviation, and the mark goes",
        name: "a name that a constructor shares with an imported one comes to be a definition there",
        name: "a numbered field gets another label that no text writes",
        name: "a numeral at a data type of another module, which gains a constructor",
        name: "a numeral through a module that passes the type on",
        name: "a numeral, and the two constructors change places",
        name: "a pattern through a module that passes it on loses its mark",
        name: "a pattern writes a constructor spelled like a derived definition behind its type, which loses it",
        name: "a projection by name, and the fields change places",
        name: "a qualifier comes for the type's module",
        name: "a qualifier of that name comes",
        name: "a qualifier of that name stands over a module that shows nothing, which comes to show an item",
        name: "a reader's own line comes to bring a second instance, through a module that stands unopened",
        name: "a record value by fields, and a field is added",
        name: "a record's literal over another, and a later field comes to name the one given",
        name: "a second instance comes to fit by what an abbreviation computes to",
        name: "a second instance that a reader's line brings takes the mark, and the look-up is refused",
        name: "a set of a set of a module that the reader does not import loses a lemma",
        name: "a shared constructor is chosen by what an abbreviation computes to, which changes",
        name: "a shared constructor that a note prints behind its type: the file's own header comes to bring the type",
        name: "a term names a derived definition that gave way, and its type loses the constructor",
        name: "a term names a derived definition, and its type gains a constructor of that name",
        name: "a term names an item by its module's whole path, and the item goes",
        name: "a term writes such a constructor behind its type, which loses it",
        name: "a type above a `mod _` block gains a constructor that is spelled like one of the block's",
        name: "an abbreviation becomes abstract",
        name: "an abbreviation over an abbreviation, three modules, and the lower one becomes abstract",
        name: "an abbreviation with a line of its own: the line gains a name, and the clause a call of it",
        name: "an argument at a record with no field, which gains one",
        name: "an implicit argument that the reader gives by name gets another name",
        name: "an item of the type's name comes in the noted file",
        name: "an open line names a field that loses pub",
        name: "an opened operator's fixity, in the record's body, changes",
        name: "an unfolding line names a definition of another module, which loses its mark",
        name: "an unused variable beside a module's name, which gains a `pattern abbrev` of that spelling",
        name: "cc by a lemma of another module whose statement changes",
        name: "clauses leave a case out because an index computes to another constructor, and it computes so no longer",
        name: "clauses that cover a data type of another module, which gains a constructor",
        name: "control: a module between comes to pass the type on, and the noted file does not bring it",
        name: "control: places move under a note of rw's that prints a constructor",
        name: "control: places move under a note of search's",
        name: "control: places move under a note on an idle name",
        name: "control: simp by a set of another module, and a comment comes",
        name: "control: two declarations of another module change places under a note",
        name: "N.z and the constructor gets another name",
        name: "N.z and the constructor takes an argument more",
        name: "N.z behind a qualifier",
        name: "N.z in a pattern",
        name: "N.z through a module that passes the type on",
        name: "N.z under another name for the type",
        name: "rw by a where-bound lemma that calls a lemma of another module, whose statement changes",
        name: "rw looks at the goal as it computes, and an abbreviation two modules down changes",
        name: "rw's rule for a side condition comes from another module and proves it no longer",
        name: "rw: a part of the goal that was no instance because of what an abbreviation computes to comes to be the first",
        name: "search by a set of another module that lists a constructor, whose type changes",
        name: "search by a set, and a lemma that proves the goal comes before the one that did",
        name: "search by a set, and the lemma that proved the goal leaves it",
        name: "search by a set: the same",
        name: "search over two where-bound functions with one motive, which are loaded when the reader comes",
        name: "search: the first lemma listed does not fit because of what an abbreviation computes to, and comes to fit",
        name: "simp proves a side condition by a hypothesis because refl does not, and refl comes to",
        name: "the bound of a level parameter that no type shows is edited",
        name: "the data type becomes a record with a field of the constructor's name",
        name: "the header brings the OTHER type that shares the constructor",
        name: "the header brings the type, and another item of its module comes under the type's name instead",
        name: "the header comes to bring an item of the name of a variable that a note shows and the clause does not write",
        name: "the header comes to bring the type under another name",
        name: "the header comes to name a constructor that is spelled like one of the file's, which a note prints",
        name: "the item that the header brings under that name is passed on by a module between, and comes from another module after",
        name: "the mark moves to the other instance that a reader's line brings, and a proof computes what the look-up found",
        name: "the module's own name as the qualifier",
        name: "the other name for the type changes",
        name: "the qualifier gets another name",
        name: "the qualifier's module brings names in and shows nothing, and a definition comes",
        name: "the root's line for a module goes",
        name: "the root's line for a module loses pub",
        name: "the same and both orders close the goal",
        name: "the same and the header brings the type",
        name: "the same and the item loses pub",
        name: "the same and the lowest definition loses unfoldable",
        name: "the same and the lowest definition's clause changes",
        name: "the same and the reader imports neither the abbreviation's module nor names its type's",
        name: "the same and the second hop loses it",
        name: "the same by rw",
        name: "the same turned round: the line comes",
        name: "the same with the abbreviation in another module, whose p the reader does not bring",
        name: "the same with the abbreviation two modules down",
        name: "the same with the lemma written in the call",
        name: "the same with the rule in a set",
        name: "the same with the set in the data type's own module, and a comment comes in the reader",
        name: "the same, and the constructor leaves the set",
        name: "the same, where a definition of that spelling comes to be marked",
        name: "the same, where the `pattern abbrev` of that spelling gains an argument",
        name: "the second type's constructor gets another name, so that nothing is shared",
        name: "the sharing type stands in another module, and its constructor gets another name",
        name: "the type gets another name in its module, and no text of the noted file writes it",
        name: "the type loses pub, and no text of the noted file writes it",
        name: "the warning names the type whole, and the file's own header comes to bring the type",
        name: "three definitions in three modules, each unfolding the one below by its line, and the lowest line goes",
        name: "to unfold gg is to unfold what its own line names, and that line goes",
        name: "turned round: a case that had to be written becomes one that cannot be met",
        name: "turned round: the binder in the other module comes to be spelled like the reader's qualifier",
        name: "turned round: the constructor of that name gets another",
        name: "turned round: the first lemma fits, and fits no longer",
        name: "turned round: the header brings it no longer",
        name: "turned round: the header brings the type no longer",
        name: "turned round: the mark comes",
        name: "turned round: the qualifier goes",
        name: "turned round: the qualifier's module shows its last item no longer",
        name: "turned round: the second data type goes",
        name: "turned round: the warning names the type short, and the header brings it no longer",
        name: "two lemmas of a set change places and the first that fits is another",
        name: "unfold in a signature, and the definition's clause changes",
        name: "unfoldable is passed on twice, and the first hop loses the mark",
        name: "what an instance's premise would be filled by loses its mark",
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
        Under {
        Under {
        Under {
        Under {
        Under {
        Under {
        Under {
        Under {
        Under {
        Under {
        Under {
        Under {
        Under {
        Under::PLAIN,
        Under::PLAIN,
        })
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
    "a constructor comes with the spelling of a derived definition",
    "a definition of a block with a parameter, and the block gains a parameter",
    "a definition that is unfolded by a line changes its clause",
    "a do block, and the bind that the header brings takes its arguments the other way round",
    "a hole comes in another module (--allow-holes)",
    "a hole of another module is filled (--allow-holes)",
    "a hole two modules down is filled (--allow-holes)",
    "a lemma comes into a set and fits first",
    "a lemma leaves a set by which another module's simp closes its goal",
    "a lemma of a set is turned round",
    "a lemma that a set holds and that fitted nowhere comes to fit first",
    "a numeral at a data type of another module, which gains a constructor",
    "a numeral, and the two constructors change places",
    "a projection by name, and the fields change places",
    "a record value by fields, and a field is added",
    "a set of a set of a module that the reader does not import loses a lemma",
    "a shared constructor is chosen by what an abbreviation computes to, which changes",
    "a term names a derived definition that gave way, and its type loses the constructor",
    "a term names a derived definition, and its type gains a constructor of that name",
    "a term writes such a constructor behind its type, which loses it",
    "an abbreviation becomes abstract",
    "an abbreviation over an abbreviation, three modules, and the lower one becomes abstract",
    "an abbreviation with a line of its own: the line gains a name, and the clause a call of it",
    "an implicit argument that the reader gives by name gets another name",
    "cc by a lemma of another module whose statement changes",
    "clauses leave a case out because an index computes to another constructor, and it computes so no longer",
    "clauses that cover a data type of another module, which gains a constructor",
    "control: simp by a set of another module, and a comment comes",
    "from t.M2 use gg\n\npub thm : (n : ℕ) → gg n ≡ n\nunfolding gg\nthm n = rfl\n";
    "N.z and the constructor gets another name",
    "N.z and the constructor takes an argument more",
    "N.z in a pattern",
    "rw by a where-bound lemma that calls a lemma of another module, whose statement changes",
    "rw looks at the goal as it computes, and an abbreviation two modules down changes",
    "rw's rule for a side condition comes from another module and proves it no longer",
    "rw: a part of the goal that was no instance because of what an abbreviation computes to comes to be the first",
    "search by a set, and a lemma that proves the goal comes before the one that did",
    "search by a set, and the lemma that proved the goal leaves it",
    "search by a set: the same",
    "search: the first lemma listed does not fit because of what an abbreviation computes to, and comes to fit",
    "simp proves a side condition by a hypothesis because refl does not, and refl comes to",
    "the data type becomes a record with a field of the constructor's name",
    "the same and both orders close the goal",
    "the same and the lowest definition's clause changes",
    "the same by rw",
    "the same turned round: the line comes",
    "the same with the abbreviation in another module, whose p the reader does not bring",
    "the same with the lemma written in the call",
    "the same with the rule in a set",
    "three definitions in three modules, each unfolding the one below by its line, and the lowest line goes",
    "to unfold gg is to unfold what its own line names, and that line goes",
    "turned round: a case that had to be written becomes one that cannot be met",
    "turned round: the first lemma fits, and fits no longer",
    "two lemmas of a set change places and the first that fits is another",
    "unfold in a signature, and the definition's clause changes",
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (CASES.iter().chain(OF_LATE_NOVEMBER))
    ),
    ),
    ),
    ),
    ),
    ),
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
    // (`Case` holds `&'static` texts, so these are leaked)
    // (A native extension's module that a text names by a path alone. That the key goes is tried in cli_native_flag.rs: there the
    // (its words name the type as the file's header lets it be written)
    // A comment comes, or two declarations change places, in another module, so that source positions in it move, under a reader whose
    // A declared constructor shares its name with those that a line names.
    // A variable that a note or a hole's goal shows and the clause does not write, beside what the header brings.
    // Behind its type's name a constructor comes before a derived definition of that spelling, which takes a prime.
    // Chains of unfolding and of passing on; a block with a parameter; an argument given by name; records; a where-bound lemma.
    // checked file holds a note. The reader is kept.
    // How a path is resolved, and a term that names an item by its module's whole path.
    // old cache keeps its file on purpose, for a run that has the key again, where a new cache gets a marker.)
    // Tactics and sets of lemmas; rw's rules for a side condition; unfolding; a constructor behind the name of its data
    // the first lemma that search tries, a case that clauses leave out, refl for a side condition.
    // The same with a made-up name: the clause binds the variable as _, and antt shows it by its hint.
    // The warning of a pattern's variable that is spelled like a constructor of its type comes and goes with another module's edit.
    // too. Then idle names on an unfolding line, and the root's lines.
    // type; do, numerals, coverage.
    // WHAT A FAILED TRY READ. A try that fails and is dropped has looked at other modules' bodies, and after an edit it may succeed:
    // What a kept note prints: a shared constructor behind its type's name, so how the TYPE can be written counts
    all_tell_the_same(
    all_tell_the_same("feature-edits", "ANTT_FEATURE_CASES", all());
    assert_eq!(LAWS, format!("{LAWS_N}\n{LAWS_OVER_N}"));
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
    fn leak<T>(all: Vec<T>) -> &'static [T] {
    let laid: Vec<(Case, &Under)> = (IN_ONE_FILE.iter())
    let text = |s: String| -> &'static str { Box::leak(s.into_boxed_str()) };
    }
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
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! A NOTE is what antt prints on an accepted declaration and keeps in the module's checked file. A HINT is a binder's name in a type, by
//! Features of the language, held over the cache: tactics and sets
//! How a case is run, and what must be the same: `common/edited.rs`. `ANTT_FEATURE_CASES=words` runs only the cases whose names hold those
//! its kinds in one fixture library, and `cli_header_alone.rs` has what a header alone looks at; these cases were made up one by one. In
//! most of them a module is edited so that a check from scratch says something else of a READER: another module, whose text stays.
//! of lemmas, `unfolding` lines and the marks `unfoldable` and `abbrev`, `pub`, `use` and `mod`, `do`, quoted texts, a constructor behind
//! the name of its data type, `rw`'s rules for a side condition, the names that antt makes up. The incremental oracle makes every edit of
//! which antt shows a variable that a clause binds as `_`: a MADE-UP name. A module SHOWS what it has `pub`. A set is a `ruleset`.
//! words (`ANTT_ONE_FILE_CASES` for the second test). A case named "the same …" or "turned round …" goes by a case shortly before it.
/// [`CLASS`] has a class, the look-up's head, paths and `add`.
/// [`LAWS`] is its two parts.
/// `cli_header_alone.rs`'s `LAWS`: a data type of three constructors, a name for it, and a law whose statement holds the constructor `z`.
/// `g`, which unfolds `f` by its own line.
/// `gg`, which unfolds `g` by its own line.
/// `h-id` (each function is the identity) and `f-g`.
/// `h` binds those two as `_`, so its note, "`rw` took the first instance … `g a t.M.z`", shows a made-up name.
/// `h` is admitted with a note, "`rw` took the first instance … `g a t.M.z`", which is kept in the module's checked file.
/// `search` takes the first lemma listed that fits.
/// A box, and a bind for it.
/// A definition in a block with a parameter.
/// A family one of whose constructors lands at the index `p n`.
/// A hole under a variable that the clause binds as `_` and whose hint is `Q`.
/// A module that shows nothing.
/// A predicate and two lemmas: `l1` proves it of `p n`, `l2` of `n`.
/// A predicate, a function that proves it of a successor, and an equation that has it as a side condition.
/// A proof that holds where `L` opens `f`, and a definition that does so.
/// A record of two fields.
/// A second data type with a constructor `z`.
/// A statement that `f-id` proves, and the start of its clause: each case writes the proof.
/// A type of numbers, a class, the head of a look-up, and paths.
/// A type whose binders `a` and `b` a clause of that type need not name.
/// An abbreviation for the successor.
/// An equation about `f (suc n)`, and a family of two indices.
/// An equation with a side condition about `p`.
/// An item `a`, to stand after [`LAWS`].
/// Cases with a project file of their own, or under a flag.
/// It holds while to unfold `gg` is to unfold `g` and `f`.
/// kept or not is then a declaration's saved record, where in the case itself it is a module's checked file.
/// More features: instances and the brackets `⦃ ⦄`, `pattern abbrev` through other modules, an `open` line's operators, labels.
/// One function marked like those of [`FNS`].
/// Paths as `std.Path` has them, and the constant path.
/// The cases that are run a second time with all their modules laid into ONE file, in their order and without their `use` lines. What is
/// The first declaration of [`LAWS`], and the rest of it: for a case that keeps the two in two modules.
/// The natural numbers.
/// The same name for the identity.
/// Three functions, each marked `unfoldable`, so that they unfold only where a line says so, and four lemmas about them: `f-id`, `g-id` and
/// Two data types that share a constructor, and a name for one of them.
/// What a reader brings of [`NAT`] and [`PATH`].
/// What a reader brings of a module that holds [`NAT`], [`PATH`] and [`FNS`].
/// What the noted module's header brings of [`LAWS`]: neither `N` nor `z`.
];
];
];
];
const BLK: &str = "mod _ (k : ℕ) where\n  abbrev pub addk : ℕ → ℕ\n  addk n = k\n";
const BY_L: &str = "\nby-l : (n : ℕ) → f n ≡ n\nunfolding L\nby-l n = rfl\n\n";
const CASES: &[Case] = &[
const CLASS: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub record D (A : Type 0) : Type 0 where\n  pub value : A\n\nabbrev pub get : (A : Type 0) ⦃d : D A⦄ → A\nget A ⦃d⦄ = d.value\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub rfl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrfl {a = a} = λ _. a\n";
const EM: &str = "x : Type 1\nx = Type 0\n";
const FDEF: &str = "unfoldable pub f : ℕ → ℕ\nf n = n\n";
const FNS: &str = "unfoldable pub f : ℕ → ℕ\nf n = n\n\nunfoldable pub g : ℕ → ℕ\ng n = n\n\nunfoldable pub h : ℕ → ℕ\nh n = n\n\npub f-id : (n : ℕ) → f n ≡ n\nunfolding f\nf-id n = rfl\n\npub g-id : (n : ℕ) → g n ≡ n\nunfolding g\ng-id n = rfl\n\npub h-id : (n : ℕ) → h n ≡ n\nunfolding h\nh-id n = rfl\n\npub f-g : (n : ℕ) → f n ≡ g n\nunfolding f g\nf-g n = rfl\n\n";
const G_OVER_F: &str = "from t.B use f\n\nunfoldable pub g : ℕ → ℕ\nunfolding f\ng n = f n\n";
const GG_OVER_G: &str = "from t.M1 use g\n\nunfoldable pub gg : ℕ → ℕ\nunfolding g\ngg n = g n\n";
const GG_THM: &str =
const HINTED: &str = "\nabbrev pub h : (g : T → T → T) → Sg g\nh g e P _ _ x = rw e x\n";
const HOLE: &str = "\npub k : (Q : T) → T\nk _ = ?\n";
const IN_ONE_FILE: &[&str] = &[
const LAWS: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n  o : N\n\nabbrev pub T : Type 0\nT = N\n\nabbrev pub naught : T\nnaught = z\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ : T → T → Type 0\na ≡ b = (i : 𝕀) → T [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub Law : (T → T → T) → Type 0\nLaw g = (n : T) → g n z ≡ n\n";
const LAWS_A: &str = "\nabbrev pub a : T\na = naught\n";
const LAWS_N: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n  o : N\n";
const LAWS_OVER_N: &str = "abbrev pub T : Type 0\nT = N\n\nabbrev pub naught : T\nnaught = z\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ : T → T → Type 0\na ≡ b = (i : 𝕀) → T [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub Law : (T → T → T) → Type 0\nLaw g = (n : T) → g n z ≡ n\n";
const MON: &str = "pub data Box (A : Type 0) : Type 0 where\n  box : A → Box A\n\ninfixl 1 ◌>>=◌\nabbrev pub ◌>>=◌ : {A C : Type 0} → Box A → (A → Box C) → Box C\n◌>>=◌ (box a) k = k a\n\n";
const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
const NOTED: &str = "\nabbrev pub h : (g : T → T → T) (e : Law g) (P : T → T → Type 0) (a b : T)\n    → P a (g b naught) → P (g a naught) (g b naught)\nh g e P a b x = rw e x\n";
const OF_LATE_NOVEMBER: &[Case] = &[
const OKS: &str = "pub data Ok : ℕ → Type 0 where\n  ok : (n : ℕ) → Ok n\n\npub l1 : (n : ℕ) → Ok (p n)\nl1 n = ok (p n)\n\npub l2 : (n : ℕ) → Ok n\nl2 n = ok n\n";
const OLD_L: &str = "unfoldable pub L : ℕ\nunfolding f\nL = zero\n";
const P_ID: &str = "abbrev pub p : ℕ → ℕ\np n = n\n\n";
const P_SUC: &str = "abbrev pub p : ℕ → ℕ\np n = suc n\n\n";
const PATH: &str = "infix 4 ◌≡◌\nabbrev pub ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub rfl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrfl {a = a} = λ _. a\n\n";
const POS: &str = "pub data Pos : ℕ → Type 0 where\n  pos : (n : ℕ) → Pos (suc n)\n\npub pos-suc : (n : ℕ) → Pos (suc n)\npos-suc n = pos n\n\npub k-id : (n : ℕ) → Pos n → h n ≡ n\nunfolding h\nk-id n _ = rfl\n\n";
const REC: &str = "pub record R : Type 0 where\n  pub a : ℕ\n  pub b : ℕ\n";
const RW: &str = "unfoldable pub f : ℕ → ℕ\nf n = n\n\npub f-id : (n : ℕ) → f (suc n) ≡ suc n\nunfolding f\nf-id n = rfl\n\npub data Two : ℕ → ℕ → Type 0 where\n  two : (a b : ℕ) → Two a b\n";
const SEARCHED: &str = "\npub thm : (n : ℕ) → Ok n\nthm n = search (l1, l2)\n";
const SG: &str = "abbrev pub Sg : (T → T → T) → Type 1\nSg g = (e : Law g) (P : T → T → Type 0) (a b : T) → P a (g b naught) → P (g a naught) (g b naught)\n";
const SHARED: &str = "pub data N : Type 0 where\n  z : N\n\npub data U : Type 0 where\n  z : U\n\nabbrev pub T : Type 0\nT = N\n";
const SIDE: &str = "unfoldable pub h : ℕ → ℕ\nh n = n\n\npub c-id : (n m : ℕ) → p m ≡ suc zero → h n ≡ n\nunfolding h\nc-id n m _ = rfl\n";
const THM: &str = "\npub thm : (n : ℕ) → suc (f n) ≡ suc n\nthm n = ";
const UNDER: &[(Case, Under)] = &[
const USEB: &str = "from t.B use ℕ, zero, suc, ◌≡◌, rfl, f, g, h, f-id, g-id, h-id, f-g\n";
const USED: &str = "T, naught, ◌≡◌, Law";
const USEU: &str = "from t.B use ℕ, zero, suc, ◌≡◌, rfl\n";
const VC: &str = "pub data Vc : ℕ → Type 0 where\n  v0 : Vc zero\n  v1 : (n : ℕ) → Vc (p n)\n";
const Z2: &str = "\npub data U : Type 0 where\n  z : U\n";
fn a_check_over_the_cache_tells_what_a_check_from_scratch_tells() {
fn all() -> impl Iterator<Item = (&'static Case, &'static Under)> {
fn so_it_does_where_the_modules_of_a_case_are_one_file() {
fn the_laws_are_their_two_parts() {
mod common;
use common::edited::{Case, Under, all_tell_the_same};
}
}
}
}
