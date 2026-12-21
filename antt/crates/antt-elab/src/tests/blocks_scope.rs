





                None => said.is_empty(),
                Some(words) => said.contains(words) && !said.contains("a bug in antt"),
                wrong.push_str(&format!("{head}: {said}\n"));
            (format!("L.{module}"), format!("{text}\n"))
            ..CheckOptions::on(stack)
            cache: dir.map(|dir| Cache { dir, threads: 0 }),
            false => format!("refused: {said}"),
            if !right {
            let (module, text) = it.split_once('\n').expect("a text");
            let errors = m.decls.iter().flat_map(|d| &d.errors);
            let right = match wanted.strip_prefix("no ") {
            let said = refusals(modules.clone(), dir);
            m.stopped.iter().chain(errors)
            true => String::new(),
            }
            };
        for dir in [None, Some(room.0.clone()), Some(room.0.clone())] {
        let (head, texts) = case.split_once('\n').expect("a head");
        let (modules, room) = (Vec::from_iter(modules), super::axioms::Room::new(name));
        let (name, wanted) = head.split_once(' ').expect("a verdict");
        let all = format!("\n{shared}{texts}");
        let c = check_modules(&roots, &mut files, opts).expect("it opens");
        let modules = all.split("\n== ").skip(1).map(|it| {
        let mut files = MemoryModules(modules.into_iter().collect());
        let opts = CheckOptions {
        let roots = Vec::from_iter(modules.iter().map(|it| it.0.clone()));
        let said = c.modules.iter().flat_map(|m| {
        let said = String::from_iter(said.map(|e| format!("{}\n", e.message)));
        match c.accepted() {
        }
        }
        });
        });
        };
      b : B
      b : N
      c : E
      c : E
      e : All e
      f : F
      from L.O use s as q
      g : N
      g = z + z + z
      infixr 5 ◌∷◌
      infixr 5 ◌∷◌
      infixr 6 ◌+◌
      q (s m) = q m
      q : N → Id N L.A.q z
      q : P
      q : P
      q : P
      q z = refl
      r : Id N q q → P → Q
      r : Id R q q → P
      t : N
      t = n
      unfolding L.A.q
      ◌∷◌ : (a l : S) → All l → All (a ∷ a ∷ l)
      ◌∷◌ : C → C → C
      ◌∷◌ : C → C → C
      ◌∷◌ : T → T → T
      ◌∷◌ : T → T → T
      ◌∷◌ : T → T → T
      ◌∷◌ : T → T → T
    a : A
    a : N
    a : N
    a : N
    a : T
    a : T
    a : T → N
    a : Type 1
    a : {n : N} → Fin (b n)
    a = search only zs
    a = T.f
    a = T.f
    a = W.b
    a = z
    a = z
    a = z
    a = z
    a b : U
    abbrev a : Bx
    abbrev pub f : N
    abbrev pub f : N
    abbrev pub f : T
    abbrev pub g : N
    abbrev pub h : N
    abbrev pub h : N
    abbrev pub k : N
    abbrev pub k : N
    abbrev pub q : N
    abbrev pub r : N
    abbrev pub y : N
    antt_terms::with_large_stack(move |stack| {
    assert_eq!(wrong, "");
    b : Id N one m.one
    b : N
    b : T → T
    b : V
    b : X.T → X.T
    b : {n : N} → Fin n → Fin (b n)
    b = refl
    blue = red
    blue = red
    c : A → T
    c : D
    c : E
    c : E
    c : E
    c : E
    c : E
    c : F
    c : N N.z
    c : T
    c : T
    c : T
    c : X
    c = z
    c d : T
    cc : C
    d : D
    d = q
    data All : S → Type 0 where
    data C : Type 0 where
    data C : Type 0 where
    data E : Type 0 where
    data P : Type 0 where
    data P : Type 0 where
    data P : Type 0 where
    data Q : Type 0 where
    data T : Type 0 where
    data T : Type 0 where
    data T : Type 0 where
    data T : Type 0 where
    e (s n) = X.o n
    e : Id S (c ∷ c ∷ c) c → F → E
    e : N → N
    e : Q2
    e : T
    e z = z
    ev (s n) = od n
    ev z = k
    f : Box N
    f : E
    f : N
    f : T → T
    f = b
    f = T.a
    f = z
    f = z
    f = z
    f = z
    f = z
    f = z
    f t = t ∷ t ∷ t
    for case in cases {
    from L.J use T
    from L.J use T
    from L.K use e as q
    from L.K use e as q
    from L.K use z
    from L.M A use f as c
    from L.M n use g as T
    from L.M use c
    from L.M z use T
    from L.O use s as c
    from M f use v as f
    from Q use Q2 as Q
    from X use f
    from X use f as g
    from Y use j
    from Y use k
    from Y ⦃p = q⦄ use c
    g : A
    g : Id N it it
    g : N
    g : N → N
    g = b
    g = f
    g = Type 0
    g = X.f n
    g = y
    g m = s k
    h : Id N g a
    h : N
    h = a
    h = M.h
    h = refl
    h = z
    infixl 5 ◌∷◌
    infixr 5 ◌∷◌
    infixr 5 ◌∷◌
    instance d : N
    instances ds = (d)
    it = z
    k : N
    k : N
    k : N
    k : Type 1
    k : Type 1
    k : Type 1
    k = o
    k = s z
    k = Type 0
    k = Type 0
    k = Type 0
    k = z
    k = z
    k = z
    k = z
    l = refl
    let mut cases = CASES.split("### ");
    let mut wrong = String::new();
    let shared = cases.next().expect("what all share");
    mk : T → T → T
    mod _ (n : N) where
    mutual
    nil : V
    nil : V
    nil : Vec
    nil one : V
    o (s n) = X.e n
    o : N → N
    o z = z
    od (s n) = ev n
    od z = z
    one = z
    one = z
    open f use *
    open f use f
    open m use one
    open r use x, y
    p : B
    p = a
    p = z
    pub a : L.O.N
    pub a : N
    pub a : N
    pub a : N
    pub a : N
    pub a : N
    pub a : N
    pub a : N
    pub a : N
    pub a : N
    pub a : N
    pub blue : C
    pub blue : C
    pub c : N
    pub c : N
    pub data B : Type 0 where
    pub data E : Type 0 where
    pub data F : Type 0 where
    pub ev : N → N
    pub f : N
    pub f : N
    pub f : N
    pub f : N
    pub from L.B.M.N2 use one
    pub from L.B.M.N2 use one
    pub from X use q as q2
    pub from X use xs
    pub from Y use g
    pub g : N
    pub g : Type 1
    pub g : U → N
    pub it : N
    pub k : N
    pub k : N
    pub l : Id N n n
    pub od : N → N
    pub one : N
    pub one : N
    pub one : N
    pub p : N
    pub p : N
    pub ruleset r = l
    pub ruleset zs = (c)
    pub ruleset zs = (c)
    pub v : N
    pub w : N
    pub x : A
    pub x : A
    pub x : A
    pub x : L.O.N
    pub x : N
    pub x : N
    pub x : Type 0
    pub y : N
    pub z : Type 1
    q : Id N f (s N.z)
    q : Id N f (s z)
    q : N
    q : P
    q : P → P → P
    q = refl
    q = refl
    q = s b
    q = z
    r : Any
    r = any z
    r = p
    record W : Type 0 where
    red : C
    red : C
    ruleset ds = (d)
    ruleset zs = (xs)
    s : {n : N} → Fin n → Fin (s n)
    s : {n : N} → Fin n → Fin (s n)
    t : C
    t : D
    t : D
    t : Id Bx a (bx q)
    t : Id N (L.A.X.f a z) z
    t : N
    t : N
    t : N
    t : N
    t : N
    t : Q
    t = a
    t = B.m
    t = c
    t = get
    t = q
    t = Q.e
    t = refl
    t = refl
    t = T.c
    t z : C
    u : Id N Y.X.q (s b)
    u : L.O.N
    u = refl
    u = T
    unfoldable pub f : N
    unfolding X.q
    use L.M n as B
    use L.M n as T
    v : Id N K.v z
    v w : V
    w = N.z
    where
    x = z
    x = z
    x = z
    y : N
    y : Y → Y
    y : Y → Y
    y = c
    y = c N.z
    z : A
    z : E
    z : E
    z : E
    z : E
    z : E
    z : F
    z : F
    z : N
    z : N
    z : T
    z : U
    z : {n : N} → Fin (s n)
    z : {n : N} → Fin (s n)
    z = Type 0
    }
    })
    ◌∷◌ : A → A → A
    ◌∷◌ : B → B → B
    ◌∷◌ : B → B → B
    ◌∷◌ : B → B → B
    ◌∷◌ : F → E → F
    ◌∷◌ : Li → Li → V
    ◌∷◌ : Li → Li → V
    ◌∷◌ : M → M → M
    ◌∷◌ : S → S → S
    ◌∷◌ : T → T → T
    ◌∷◌ : T → T → T
  a + b = a
  a + b = a
  a : B
  a : C
  a : Id N B.O.I.f z
  a : Id N fu z
  a : Id N T.c (s z)
  a : K → N
  a : L.A.T → N
  a : L.O.N
  a : L.O.N
  a : M → N
  a : M → N
  a : N
  a : N
  a : N
  a : N
  a : N
  a : N
  a : N
  a : N
  a : N
  a : N
  a : N
  a : N
  a : N
  a : N
  a : N
  a : N
  a : T
  a : T
  a : T
  a : T
  a : T
  a : T → N
  a : T → N
  a : T → N
  a : T → N
  a : T → N
  a : T → N
  a : T.I → T
  a : Type 0
  a : Type 1
  a : Vec
  a : Vec → N
  a : Y → N
  a = C.blue
  a = Dec ⊥
  a = j
  a = K.k
  a = K.k
  a = K.k
  a = K.k
  a = L.O.z
  a = M.f
  a = M.f
  a = M.g
  a = M.g
  a = n
  a = n
  a = nil
  a = one
  a = one
  a = one
  a = q
  a = refl
  a = refl
  a = refl
  a = s z
  a = s z
  a = search only X.xs
  a = t
  a = T.c
  a = T.f
  a = T.f
  a = T.f
  a = T.f
  a = T.f L.O.z
  a = T.v
  a = Type 0
  a = X
  a = Y.c
  a = z
  a = z
  a = z
  a = z
  a = z
  a = z
  a = z
  a = z
  a = z
  a _ = len
  a b : Dec
  a b : Dec
  a b : T
  a b : T
  a b : T
  a b : U
  a b : U
  a t = T.f
  a t = T.g
  a_b : T → T
  abbrev a : Bx
  abbrev b : Bx
  abbrev b : Bx
  abbrev f : N
  abbrev f : N
  abbrev f : R
  abbrev pub a : N
  abbrev pub a : N
  abbrev pub c : Bx
  abbrev pub c : Bx
  abbrev pub c : Bx
  abbrev pub c : Bx
  abbrev pub c : Bx
  abbrev pub c : Bx
  abbrev pub c : Bx
  abbrev pub c : Bx
  abbrev pub c : Bx
  abbrev pub c : Bx
  abbrev pub f : N
  abbrev pub f : N
  abbrev pub f : N
  abbrev pub f : N
  abbrev pub f : N
  abbrev pub f : N
  abbrev pub f : N
  abbrev pub f : N
  abbrev pub f : N
  abbrev pub f : N
  abbrev pub f : N
  abbrev pub f : N
  abbrev pub f : N
  abbrev pub f : N
  abbrev pub f : N → N
  abbrev pub f : N → N
  abbrev pub f : Q.N
  abbrev pub f : T → N
  abbrev pub f : T → N
  abbrev pub flip : T → T
  abbrev pub g : N
  abbrev pub g : N
  abbrev pub g : N
  abbrev pub g : N
  abbrev pub g : N
  abbrev pub g : N
  abbrev pub g : N
  abbrev pub g : R → A
  abbrev pub g : Type k
  abbrev pub I : Type 0
  abbrev pub idf : A → A
  abbrev pub k : N
  abbrev pub k : N
  abbrev pub k : N
  abbrev pub k : N
  abbrev pub k : N
  abbrev pub k : N
  abbrev pub k : N
  abbrev pub p : N
  abbrev pub p : N
  abbrev pub Q : R
  abbrev pub Q : R
  abbrev pub Q : R
  abbrev pub Q : R
  abbrev pub r : Q
  abbrev pub t : T
  abbrev pub T : Type ((u ⊔ v) + 1)
  abbrev pub T : Type (u + 1)
  abbrev pub T : Type u
  abbrev pub two : N
  abbrev pub U : Type (u + 1)
  abbrev pub v : N
  abbrev pub w : N
  abbrev pub ⊥ : Type 0
  abbrev pub ◌+◌ : N → N → N
  any : {A : Type 0} → A → Any
  ap_cons = z
  ap_map = z
  b : B
  b : C
  b : Dec.k → Type 0
  b : N
  b : N
  b : N
  b : N
  b : N
  b : N
  b : N
  b : N
  b : N
  b : N
  b : N
  b : T
  b : T → N
  b = C.blue
  b = len a
  b = search only L.A.X.xs
  b = search only xs
  b = t
  b = T.c
  b = T.f
  b = T.lt
  b = T.lt
  b = T.lt
  b = V.x
  b = X.a
  b = z
  b = z
  b = z
  b = z
  b = ⟨ n ⟩
  b _ = Dec ⊥
  Below : Type 1
  Below = Type 0
  bx : N → Bx
  bx : N → Bx
  bx : N → Bx
  bx : N → Bx
  bx : N → Bx
  bx : N → Bx
  bx : N → Bx
  bx : N → Bx
  bx : N → Bx
  bx : N → Bx
  c : A
  c : C
  c : D
  c : D
  c : D
  c : D
  c : Id N one a
  c : L
  c : L
  c : L
  c : N
  c : N
  c : S
  c : T
  c : T
  c : T
  c : T
  c : T
  c : T
  c : T
  c : X
  c : Y.X
  c = bx p
  c = bx p
  c = bx p
  c = bx p
  c = bx p
  c = bx p
  c = bx p
  c = bx p
  c = bx p
  c = bx p
  c = N.z
  c = refl
  c = t
  c = Type 0
  c = Y.X.c
  c = z
  c = z
  c = z
  c = z
  cons : T → T
  cons : T → T
  d : N
  d : N
  d : N
  d : N
  d = q
  d = q
  d = q
  d = q
  d = q
  d = record { it = n }
  d = z
  data A : Type 0 where
  data A : Type 0 where
  data B : Type 0 where
  data B : Type 0 where
  data B : Type 0 where
  data E : Type 0 where
  data E : Type 0 where
  data E : Type 0 where
  data E : Type 0 where
  data E : Type 0 where
  data F : Type 0 where
  data F : Type 0 where
  data Fin : N → Type 0 where
  data Fin : N → Type 0 where
  data N : L.O.N → Type 0 where
  data Q2 : Type 0 where
  data S : Type 0 where
  data T : Type 0 where
  data T : Type 0 where
  data T : Type 0 where
  data V : Type 0 where
  data V : Type 0 where
  Dec = Type 0
  diag = z
  e : Bag
  e : E
  e : E
  e : E
  e : Li
  e : Li
  e : N
  e : S
  e : S
  e : S
  e : S
  e : S
  e : U
  e : U
  e = z
  ext = z
  f (c _) = s z
  f (s n) = g where
  f (s n) = s (X.f n)
  f : B.U → N
  f : D
  f : Id N x x
  f : N
  f : N
  f : N
  f : N
  f : N
  f : N
  f : N
  f : N → N
  f : N → N
  f : R → N
  f : S → S
  f : S → S
  f : T
  f : U → N
  f : U → N
  f : U → N
  f = a
  f = a
  f = a
  f = a
  f = b
  f = b
  f = b
  f = g
  f = n
  f = record { f = s z }
  f = refl
  f = s L.A.f
  f = s n
  f = s N.z
  f = s X
  f = s z
  f = s z
  f = s z
  f = su (s z)
  f = v
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f = z
  f _ = z
  f a = z
  f a = z
  f b = z
  f n = g n where
  f r = R.ext
  f s = s ∷ s
  f t = t ∷ t ∷ t
  f t = t.a
  f two = z
  f u = U.a u
  f z = k
  f z = z
  f z = z
  flip a = b
  flip T.b = a
  flip x = x
  from B use c
  from B use f
  from B use mk as ◌∷◌
  from B use N
  from B use N
  from B use N
  from B use N
  from B use Y
  from B use z
  from B use ◌+◌
  from B use ◌∷◌
  from Bag use Bag
  from Bag use size, nil
  from Box use it
  from K n use k as j
  from K use N
  from K use N
  from L use O.N, O.z, O.s
  from L.A use f
  from L.A.R use R
  from L.A.T use a, t
  from L.A.X use f
  from L.A.X use f
  from L.B n use R
  from L.B use fu
  from L.B use K
  from L.B use K
  from L.B use M
  from L.B use M
  from L.B use N
  from L.B use one as nil
  from L.B use T
  from L.B use U
  from L.C use i
  from L.J use T
  from L.J use T
  from L.J use T
  from L.J use T
  from L.J use T
  from L.K use e as q
  from L.K use T
  from L.K use z
  from L.K use z
  from L.M k use e
  from L.M L.O.N use c
  from L.M L.O.z use g as T
  from L.M L.O.z use it
  from L.M n use T, t as q
  from L.M n use u as q
  from L.M n use X
  from L.M n use ◌∷◌ as q
  from L.M use ◌+◌
  from L.O use N, z
  from L.O use N, z
  from L.O use N, z
  from L.O use one
  from L.O use one
  from L.O use one
  from L.O use one
  from L.O use one
  from L.O use one as i
  from L.O use one as i
  from L.O use one as it
  from L.O use one as z
  from L.O use s as q
  from L.O use s as z
  from L.O use s as z
  from L.O use z
  from L.O use z
  from L.O use z as a, s as b
  from L.O use z as q
  from L.O.N use s as su
  from L.P.X use g
  from L.T use ◌∷◌
  from L.T use ◌∷◌
  from M use z, s as up
  from N use a
  from N use N
  from N use N, one
  from N use w
  from N use z
  from N use z
  from N use z
  from N use z
  from N use z
  from O use z
  from Q use a
  from Q use a as u, v as Q
  from Q use N as Q
  from Q use one
  from Q use S
  from R use f
  from R use R
  from T use c
  from T use c as d
  from T use f
  from T use f
  from T use f
  from T use f as g
  from T use f as T
  from T use g
  from T use g
  from T use T
  from T use T
  from T use T
  from T use T, f
  from T use T, f
  from T use T, f
  from V use a
  from V use c as a
  from V use V
  from V use V
  from Vec N use len
  from Vec N use len
  from Vec n use len
  from Vec n use Vec
  from Vec N use Vec, nil
  from Vec N use Vec, nil
  from Vec z use len
  from Vec z use Vec, nil
  from W n use s
  from W n use w
  from W use i
  from W use s
  from W z use w
  from X a use q
  from X N.z use d
  from X use C
  from X use C
  from X use c
  from X use i as j
  from X use i1
  from X use nil
  from X use r
  from X z use f as g
  from Y use
  from Y use c
  from Y use Dec
  from Y use i
  from Y use k
  from Y use k
  from Y use Q
  from Y use T
  from Y use t
  from Y use v as c
  from Y use X
  from Y use X
  from Y use z
  from Y use z
  from Y ⦃p = m⦄ use c
  from Y ⦃p = q⦄ use c
  from Y ⦃p = q⦄ use c
  from Y ⦃p = q⦄ use c
  from Y ⦃p = q⦄ use c
  from Y ⦃p = q⦄ use c
  from Y ⦃p = q⦄ use c
  from Y ⦃p = s z⦄ use c
  from Z use i
  from Z use k
  from Z z use Q
  g : B → B
  g : L.K.U
  g : N
  g : N
  g : N
  g : N
  g : N
  g : N
  g : N
  g : N
  g : R → N
  g : T → N
  g : T → N
  g = a
  g = f
  g = f
  g = f
  g = f
  g = f a
  g = h.a
  g = L.K.u
  g = L.M.x
  g = L.O.z
  g = n
  g = Nat.one
  g = o
  g = R.a
  g = s f
  g = s X.f
  g = Type l
  g = V
  g = v
  g = X.f
  g = z
  g = z
  g = z
  g = z
  g = z
  g = z
  g = z
  g = z
  g = z
  g = z
  g = z
  g = z
  g = z
  g f = f
  g r = r.x
  g t = f
  g t = f
  g t = f
  h : Box N
  h : Box N
  h : Id N f (s z)
  h : Id N K.k (s z)
  h : Id N X.f (s z)
  h : Id T T.f T.a
  h : L.O.N
  h : N
  h : S
  h : T
  h : U → N
  h = c
  h = g
  h = g
  h = Id.g
  h = refl
  h = refl
  h = refl
  h = refl
  h = U.g
  i : N
  i : N
  i : N
  I = N
  i = nope
  i = record { v = s z }
  i = record { v = s z }
  i = record { v = s z }
  i = record { v = s z }
  i = record { v = z }
  i = record { v = z }
  i = z
  i = z
  i = z
  i1 = nope
  i1 = record { v = z }
  i1 = record { v = z }
  i1 = record { v = z }
  i1 = record { v = z }
  i2 = record { v = s z }
  i2 = z
  idf x = x
  infixl 5 ◌+◌
  infixl 5 ◌+◌
  infixl 5 ◌∷◌
  infixl 5 ◌∷◌
  infixl 5 ◌∷◌
  infixl 5 ◌∷◌
  infixl 5 ◌∷◌
  infixl 5 ◌∷◌
  infixl 5 ◌∷◌
  infixl 6 ◌+◌
  infixl 6 ◌+◌
  infixl 6 ◌op◌
  infixr 5 ◌+◌
  infixr 5 ◌∷◌
  infixr 5 ◌∷◌
  infixr 5 ◌∷◌
  infixr 5 ◌∷◌
  infixr 6 ◌+◌
  instance abbrev pub d : Box N
  instance i : C
  instance i : C
  instance i1 : C
  instance i2 : C
  instance i2 : Nope
  instance pub i : C
  instance pub i : C
  instance pub i : C
  instance pub i : C
  instance pub i : C
  instance pub i1 : C
  instance pub i1 : C
  instance pub i1 : C
  instance pub i1 : C
  instance pub j : C
  instance pub j : C
  it : U
  j = record { v = s z }
  j = record { v = z }
  k : N
  k : N
  k = N.z
  k = s z
  k = s z
  k = s z
  k = s z
  k = z
  k = z
  k = z
  k = z
  k = z
  k = z
  k = z
  k = z
  k = z
  k = z
  k = z
  l1 = p b
  law : Id N (z op z) z
  lem = p k
  len v = z
  m = z
  mk : D
  mk : E
  mod _ (a : N) where
  mod _ (a : N) where
  mod _ (b : A) where
  mod _ (b : N) where
  mod _ (k : L.O.N) where
  mod _ (m : L.O.N) where
  mod _ (m : L.O.N) where
  mod _ (m : M) where
  mod _ (m : N) where
  mod _ (m : Nope) where
  mod _ (n : L.O.N) where
  mod _ (n : L.O.N) where
  mod _ (n : L.O.N) where
  mod _ (n : L.O.N) where
  mod _ (n : N) where
  mod _ (n : N) where
  mod _ (n : N) where
  mod _ (n : N) where
  mod _ (n : N) where
  mod _ (q : N) where
  mod _ (r : R) where
  mod _ where
  mod _ where
  mod a where
  mod a where
  mod Dec where
  mod Dec where
  mod f where
  mod I where
  mod K where
  mod K where
  mod L where
  mod N where
  mod refl where
  mod T where
  mod T where
  mod T where
  mod T where
  mod U where
  mod Unit where
  mod W where
  mod X where
  mod X where
  mod X where
  mod X where
  mod X where
  mod X where
  mod X where
  mod X where
  mod X where
  mod X where
  mod X where
  mod Y where
  mod Y where
  mod Y where
  mod Y where
  mod Y where
  mod Y where
  mod Y where
  mod Y where
  mod Y where
  mod Y where
  mod Z (n : N) where
  mod Z where
  mod Z where
  mod Z where
  mutual
  mutual
  mutual
  n = z
  N2 = z
  nil : Bag
  nil : Li
  nil : Li
  nil : Li
  nil : M
  nil : Vec
  nil one : T
  one : Fin (s (s z))
  one : K
  one : N
  one : N
  one = L.A.one
  one = s z
  one = z
  one two : Unit
  open r use *
  open r use *
  open r use f
  open r use g
  open r use h
  open r use it as z
  p : (n : N) → P n
  p : (n : N) → P n
  p : P
  p = a
  p = a
  p = z
  pattern abbrev pub two : N
  pub a : N
  pub a : N
  pub a : N
  pub a : N
  pub a : N
  pub a : N
  pub a : N
  pub a : N
  pub a : N
  pub a : N
  pub a : N
  pub a : N
  pub a : N
  pub a : N
  pub a : N
  pub a : N
  pub ap_cons : N
  pub ap_map : N
  pub c : N
  pub c : N
  pub c : N
  pub c : N
  pub c : N
  pub c : N
  pub c : N
  pub c : Type 1
  pub d : N
  pub d : N
  pub data C : Type 0 where
  pub data C : Type 0 where
  pub data C : Type 0 where
  pub data C : Type 0 where
  pub data C : Type 0 where
  pub data D : Type 0 where
  pub data D : Type 0 where
  pub data D : Type 0 where
  pub data E : Type 0 where
  pub data E : Type 0 where
  pub data E : Type 0 where
  pub data E : Type 0 where
  pub data E : Type 0 where
  pub data E : Type 0 where
  pub data E : Type 0 where
  pub data F : Type 0 where
  pub data F : Type 0 where
  pub data Fin : N → Type 0 where
  pub data M : Type 0 where
  pub data N : Type 0 where
  pub data N : Type 0 where
  pub data N : Type 0 where
  pub data P : Type 0 where
  pub data P : Type 0 where
  pub data T : Type 0 where
  pub data T : Type 0 where
  pub data T : Type 0 where
  pub data T : Type 0 where
  pub data T : Type 0 where
  pub data T : Type 0 where
  pub data T : Type 0 where
  pub data U : Type 0 where
  pub data U : Type 0 where
  pub data V : Type 0 where
  pub data V : Type 0 where
  pub data V : Type 0 where
  pub data V : Type 0 where
  pub data V : Type 0 where
  pub data Vec : Type 0 where
  pub data X : Type 0 where
  pub data Y : Type 0 where
  pub data Y : Type 0 where
  pub Dec : Type 1
  pub diag : N
  pub ext : N
  pub f : Id N n n
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub f : N
  pub flip : S → S
  pub from B use z
  pub from Bag use Bag
  pub from I use f
  pub from K use *
  pub from K use k
  pub from K use k as v
  pub from K use N
  pub from K use N
  pub from K use N, a as b, b as a
  pub from L.B use M
  pub from L.B use M, O
  pub from L.B use ◌+◌
  pub from L.B.M use N2
  pub from L.B.M use N2
  pub from L.K use Q, q
  pub from L.O use Box as Y
  pub from L.O use N
  pub from L.O use N
  pub from L.O use one
  pub from L.O use one
  pub from L.O use one
  pub from L.O use one as a
  pub from L.O use one as c
  pub from L.O use one as diag
  pub from L.O use one as u
  pub from L.O use one as x
  pub from L.O use s
  pub from L.O use s as z
  pub from L.O use z
  pub from L.O use z
  pub from L.O use z
  pub from L.O use z
  pub from L.P use m
  pub from L.V {1} use T
  pub from W use f
  pub from W use m
  pub from W use T
  pub from W use y
  pub from X use a
  pub from X use c
  pub from X use uno
  pub from Y use a
  pub from Y use g
  pub from Y use p
  pub from Y use p
  pub from Y z use y
  pub from Y.R use x
  pub g : L.O.N
  pub g : L.O.N
  pub g : N
  pub g : N
  pub g : N
  pub g : N
  pub g : N
  pub g : N
  pub g : N
  pub g : N
  pub g : N
  pub g : N
  pub g : N
  pub g : N
  pub g : Type (l + 1)
  pub h : L.O.N
  pub instances S = (i)
  pub instances S = (j)
  pub it : A
  pub k : N
  pub k : N
  pub k : N
  pub k : N
  pub k : N
  pub k : N
  pub k : N
  pub k : N
  pub l1 : P b
  pub lem : P k
  pub len : Vec → N
  pub m : N
  pub mod C where
  pub mod C where
  pub mod I where
  pub mod In (w : N) where
  pub mod M where
  pub mod N where
  pub mod N where
  pub mod N2 where
  pub mod N2 where
  pub mod N2 where
  pub mod N2 where
  pub mod O where
  pub mod R where
  pub mod r where
  pub mod V where
  pub mod X (b : N) where
  pub mod X (b : N) where
  pub mod X where
  pub mod X where
  pub mod Y where
  pub mod Y where
  pub mod Z where
  pub n : N
  pub N2 : N
  pub one : N
  pub p : N
  pub r : Box N
  pub record N2 : Type 0 where
  pub record Q : Type 0 where
  pub record R (A : Type 0) : Type 0 where
  pub record R : Type 0 where
  pub record R : Type 0 where
  pub record R : Type 0 where
  pub record R : Type 0 where
  pub record R : Type 0 where
  pub record R : Type 1 where
  pub record T : Type 0 where
  pub record T : Type 0 where
  pub record T : Type 0 where
  pub record T : Type 0 where
  pub record T : Type 0 where
  pub record X : Type 0 where
  pub record Y : Type 0 where
  pub ruleset rs = (l0, l1)
  pub ruleset ws = (c)
  pub ruleset ws = (c)
  pub ruleset ws = (i)
  pub ruleset xs = (W.ws)
  pub ruleset zs = (c)
  pub s : N
  pub s : N
  pub s : N
  pub T : N
  pub t : N
  pub t : T
  pub T : Type (u + 1)
  pub tail_a_b_0 : N
  pub tail_cons : N
  pub tail_nil_0 : N
  pub use L.O as M
  pub v : N
  pub v : N
  pub v : N
  pub v : N
  pub v : N
  pub v : N
  pub v : N
  pub v : N
  pub v : N
  pub v : N
  pub v : N
  pub v : N
  pub v : N
  pub v : N
  pub v : N
  pub v : N
  pub v : N
  pub V : R
  pub w : N
  pub w : N
  pub x : L.O.N
  pub X : N
  pub x : N
  pub X : R
  pub X : R
  pub x : Type 1
  pub y : Id N x (s z)
  pub y : L.O.N
  pub y : N
  pub y : N
  pub y : N
  pub Y : R
  pub z : N
  pub ◌+◌ : N → N → N
  pub ◌+◌ : Type 0 → Type 0 → Type 0
  pub ◌+◌ : Type 0 → Type 0 → Type 0
  q : Id N L.A.q z
  q : Id N L.A.q z
  q : N
  q : N
  q : N
  q : Q
  q : R
  q : R
  q : Type 1
  q = R.p
  q = R.q
  Q = record { a = n }
  Q = record { a = n }
  Q = record { a = z }
  Q = record { a = z }
  q = refl
  q = refl
  q = Type 0
  q = z
  q = z
  r : Q
  r : Q
  r = Q.q
  r = record { it = z }
  record K : Type 0 where
  record K : Type 0 where
  record Q : Type 0 where
  record Q : Type 0 where
  ruleset xs = (c)
  ruleset xs = (c)
  ruleset xs = (c)
  ruleset xs = (c)
  s : Id N (h).it z
  s : Id N h.it z
  s : N → N
  s : S
  s = a
  s = z
  s = z
  s n + m = s (n + m)
  s n + m = s (n + m)
  t (s n) = n
  t : Bag
  t : Bag → N
  t : Id Bx a (bx q)
  t : Id L.O.N V.n L.O.z
  t : Id N (get N) N.z
  t : Id N (L.A.X.f z) (s z)
  t : Id N (z + z + z) z
  t : Id N e k
  t : Id N f (s z)
  t : Id N get i.v
  t : Id N k z
  t : Id N L.A.q z
  t : Id N one (s z)
  t : Id N q z
  t : Id N Q.a z
  t : Id N T.c (s z)
  t : Id N Y.y c
  t : Id N z z
  t : Id Q Q.r q
  t : Id T nil T.one
  t : L.O.N
  t : N
  t : N
  t : N
  t : N
  t : N
  t : N
  t : N
  t : N
  t : N
  t : N
  t : N
  t : N
  t : N
  t : N
  t : N
  t : N
  t : N
  t : N
  t : N
  t : N
  t : N
  t : N
  t : N
  t : N
  t : N → N
  t : Q
  t : T
  t : T
  t : T
  t : Type 0
  t : Type 0
  t : Type 0
  t : Type 0
  t : Type 0
  t : Type 0
  t : Type 1
  T = A
  t = a
  t = a
  t = Bag.e
  t = c
  t = Dec ⊥
  t = Dec ⊥
  t = Dec ⊥
  t = Dec ⊥
  t = e ∷ e ∷ e
  t = f
  t = get
  t = get
  t = get
  t = get
  t = get
  t = get
  t = get
  t = get
  t = get
  t = get
  t = get
  t = get
  t = get
  t = n
  t = n
  t = n + n + n
  t = q
  t = Q.one
  t = refl
  t = refl
  t = refl
  t = refl
  t = refl
  t = refl
  t = refl
  t = refl
  t = refl
  t = refl
  t = refl
  t = refl
  t = refl
  t = refl
  t = refl
  t = refl
  t = refl
  t = refl
  t = s
  t = s
  t = T.flip T.a
  T = Type (u ⊔ v)
  t = Type 0
  T = Type u
  T = Type u
  t = Unit {0}
  t = w
  t = W.X.a
  T = z
  t = z
  t = z
  t = z
  t _ = size nil
  t f : B
  t f : B
  t f : B
  t z = z
  t2 : Id N X.f (s n)
  t2 = refl
  tail_a_b_0 = z
  tail_cons = z
  tail_nil_0 = z
  two = s (s N.z)
  two = s (s z)
  u : Id A (a ∷ a ∷ a) (a ∷ (a ∷ a))
  u : Id Bx b (bx q)
  u : Id Bx b (bx q)
  u : L.A.T
  u : M
  u : N
  u : N
  u : N
  u : N
  u : R → Id N n n
  u : T
  u : Type 0
  u : U
  u : U
  u : U
  u : X.V
  u = a
  u = f
  u = get
  u = nil
  u = q
  u = q
  u = refl
  u = refl
  u = refl
  u = T.NoConfusion N a a refl
  U = Type u
  u = up (it (record { it = z }))
  u = w
  u = z N.z
  unfoldable pub f : N
  unfoldable pub from L.A.K.T use k
  unfoldable pub from P use v
  unfoldable pub from Q use one as uno
  unfoldable pub k : N
  unfoldable pub v : N
  unfolding a
  unfolding K = f
  unfolding L.A.q
  unfolding L.A.X.q
  unfolding one
  unfolding q
  unfolding q
  unfolding q
  unfolding q
  unfolding q = (L.A.q)
  unfolding x
  unfolding Y.f
  use B as f
  use L.A.R
  use L.A.R
  use L.B
  use L.K.Dec
  use L.K.Dec
  use L.K.T
  use L.K.T
  use L.K.T
  use L.K.T
  use L.K.T
  use L.K.T
  use L.M z as ⟨◌⟩
  use L.Nat
  use L.O as Dec
  use L.O as Q
  use L.O as Q
  use L.O as Q
  use L.O as tt
  use L.V {0} as Q
  use Q as Q
  use Q as Q
  use T as Z
  use V.V
  use X as T
  use X.C
  use X.C
  use Y as Dec
  use Y as X
  use Y z as W
  use Y.r
  v : B
  v : E
  v : Id N q (s a)
  v : Id N x T.x
  v : L.A.T
  v : N
  v : N
  v : N
  v : N
  v : N
  v : N
  v : T
  v : Vec
  v = c
  v = n
  v = p ∷ p ∷ p
  V = record { a = z }
  v = refl
  v = refl
  v = s z
  v = s z
  v = t
  v = z
  v = z
  v = z
  v = z
  w = a
  w = q
  w = X.r z
  X : D
  x : N
  X : R
  x = Discrete.one
  X = record { a = z }
  X = record { a = z }
  X = record { a = z }
  x = Type 0
  X = z
  x = z
  y : Id Y.V c Y.v
  y : N
  y : N
  y : N
  y : Q.T
  y : Unit {0}
  y = a
  y = a
  y = it
  y = len nil
  y = len Vec.nil
  y = m
  y = n
  Y = record { a = z }
  y = refl
  y = refl
  y = tt
  y = V.x
  yes : Dec
  z + m = m
  z + m = m
  z : E
  z : E
  z : E
  z : N
  z : N
  z : P
  z : W
  z = s N.z
  ⊥ = N
  ◌op◌ : N → N → N
  ◌∷◌ : A → A → A
  ◌∷◌ : D → D → D
  ◌∷◌ : Li → Li → Li
  ◌∷◌ : Li → Li → Li
  ◌∷◌ : P → P → P
  ◌∷◌ : Q → Q → Q
  ◌∷◌ : S → S → S
  ◌∷◌ : S → S → S
  ◌∷◌ : S → S → S
  ◌∷◌ : S → S → S
  ◌∷◌ : S → S → S
  ◌∷◌ : S → S → S
  ◌∷◌ : S → S → S
  ◌∷◌ : S → S → S
  ◌∷◌ : S → S → S
  ◌∷◌ : S → S → S
  ◌∷◌ : S → S → S
  ◌∷◌ : S → S → S
  ◌∷◌ : S → S → S
  ◌∷◌ : S → S → S
  ◌∷◌ : S → S → S
  ◌∷◌ : S → S → S
  ◌∷◌ : S → S → S
  ◌∷◌ : S → S → S
  ◌∷◌ : S → S → S
  ◌∷◌ : T → T → T
  ◌∷◌ : T → T → T
  ◌∷◌ : T → T → T
  ◌∷◌ : T → T → T
  ◌∷◌ : T → T → T
  ◌∷◌ : T → T → T
  ◌∷◌ : T → T → T
";
### a-leaf-named-like-its-applied-module ok
### a-line-parts-no-constructors no another name
### a-line-reads-the-nearer ok
### a-plain-line-hides-no-constructor no another name
### a-row-twice no another name
### a-type-and-its-block-below ok
### above-block no further down
### above-hide no further down
### advice-below-a-line-at-a-type no `from L.O use one`
### after-bare no not in scope
### alias-inside ok
### alias-of-an-open-block no open here
### alias-of-own-instance no instance
### alias-outlives ok
### alias-since-behind-a-type no further down
### alias-then-type ok
### an-open-reads-the-nearer ok
### anon-in ok
### applied-abroad no cannot pass it on
### applied-con no another name
### applied-fixity-hides no not a constructor
### applied-foreign-line no cannot pass it on
### applied-head-above-its-type ok
### applied-over-a-refused-first-line no the block `X` was refused
### applied-over-block ok
### applied-through-a-blocks-name ok
### applied-through-its-own-name ok
### bad-head no `Nope` is not
### bare-beside-block no further down
### below-inside ok
### beside-a-type-ap-of-its-own no spelled like a member
### beside-a-type-no-derived-name ok
### beside-a-type-tail-of-its-own no spelled like a member
### beside-con no block
### beside-def ok
### beside-type ok
### beside-type2 ok
### between-a-block-and-its-type no further down
### blank-param ok
### block-like-a-prelude-constructor ok
### block-then-its-type ok
### brought-con no brings it
### brought-since-under-a-block no not in scope
### brought-type ok
### bundle-alone no too many arguments
### by-prefix no not a constructor
### child ok
### child-before-a-definition ok
### child-covered no further down
### child-head-above-its-type ok
### child-hidden-twice ok
### child-name no child
### child-name-inner ok
### con-behind-type ok
### con-leak no not a constructor
### con-line ok
### con-line-ends no not a constructor
### con-line-leak no not a constructor
### con-share ok
### constructor-below-an-applied-line no already
### constructor-since-shared no a
### constructor-since-under-a-block no not in scope
### constructor-to-come-under-an-applied-line no further down
### constructor-under-a-later-name ok
### data ok
### declared-later-beside-a-sections-type no another name
### def-above-nested no no member
### def-between-parts no no member
### def-in-its-block no projects
### def-own-above no no member
### def-private-block no `pub` too
### def-private-nested no `pub` too
### derived ok
### derived-by-a-row no another name
### derived-since no another name
### empty-group-in-place ok
### empty-levels ok
### face-of-a-block ok
### face-of-a-block-def ok
### field-as-con no another name
### field-on ok
### file-name-below no further down
### file-name-below-outside ok
### fin-in-a-block ok
### first no does not take
### first-field no does not take
### first-line-above-a-name ok
### first-none ok
### fixity-below-a-line no fixity
### fixity-below-an-inner-section ok
### fixity-by-a-line no ◌∷◌
### fixity-in-a-mutual-block ok
### fixity-in-a-where-under-a-line no not declared
### fixity-in-its-own-type-in-a-section ok
### fixity-kept-over-openings ok
### fixity-of-a-line-around no fixity
### fixity-of-a-refused-section no was not admitted
### fixity-of-the-outer-section ok
### from-a-childs-block ok
### glob-covered ok
### glob-in-a-block no only in the header
### glob-top no only in the header
### globs-bring-no-block ok
### head-above-a-module no further down
### head-above-a-value no further down
### head-above-its-item ok
### header ok
### header-hides ok
### header-mod no header alone
### hidden-by-an-alias-first no not a constructor
### hidden-child-makes-no-ring ok
### hidden-constructor-stays-hidden no not a constructor
### hidden-stays-hidden no not a constructor
### hides ok
### hides-one-constructor ok
### hides-what-its-table-shares no another name
### inner-line-over-block ok
### inside no open here
### inst ok
### inst-back ok
### inst-both no instance
### inst-gone no instance
### inst-hidden ok
### inst-hidden-above ok
### inst-leak no instance
### inst-other-name ok
### inst-refused-then-made no not in scope
### instance-hidden-ahead ok
### item-over-block ok
### item-over-child ok
### item-over-child-above no further down
### item-then-block-later ok
### its-own-name-twice ok
### kept-by-a-line no `pub`
### kept-name-covered no another name
### known-ends ok
### leaf-hides-its-head ok
### levels ok
### levels-after-terms no arguments already
### levels-alias-again ok
### levels-behind-what-wants-terms ok
### line-above-hiding no further down
### line-at-a-brought-type ok
### line-at-a-parameter-like-a-type no leads to no module
### line-at-a-type-by-a-members-own-name no is a type here
### line-at-a-type-of-two-lines ok
### line-at-a-type-takes-members-alone no is a type here
### line-at-a-type-to-come no further down
### line-at-an-applied-type ok
### line-at-an-own-type no is a type here
### line-below no not in scope
### line-hides-later ok
### line-hides-no-late-instance no instance
### line-hides-own-instance ok
### line-over-block no another name
### line-then-block no another name
### line-through-a-refused-block no the block `O` was refused
### lines-gone no not in scope
### lines-in ok
### local-hides ok
### lone-alias ok
### member no member
### member-above-own-type no has no
### member-above-own-type-prelude no further down
### member-in-own-type no has no
### member-of-a-brought-type no member
### member2 no member
### members-of-a-block-by-name ok
### module-between ok
### module-then-type no further down
### nested ok
### nested-beside no it is a block
### nested-beside-a-line ok
### nested-member ok
### no-fixity-beside-an-inherited-one no another name
### no-fixity-since no fixity
### no-fixity-under-a-plain-name no fixity
### not-read-past-a-definition-to-come no `q`
### one-type-above-a-later-line no another name
### one-type-above-an-outer-line no another name
### one-type-beside-a-pub-row no another name
### one-type-since ok
### open-beside no already
### open-covered no further down
### open-in ok
### open-in-a-where-over-a-block no further down
### open-over-a-blocks-line ok
### operator-under-a-module no not in scope
### ops ok
### ops-gone no not in scope
### other-levels-are-not-the-same no another name
### outer-line-inner-constructor no fixity
### own-clauses ok
### own-con-kept ok
### own-constructor-behind-a-line no another name
### own-declaration-over-a-child no `K
### own-head-then-another-module no further down
### own-head-under-a-cover no further down
### own-instance-stays no instance
### own-levels no cannot pass it on
### own-passes no cannot pass it on
### own-path ok
### own-path-beside-brought no L.A.T.c
### own-path-of-a-brought-name no write the path of the module that declares it
### own-use ok
### own-use2 no the file itself
### own-use3 no the file itself
### own-where no has no `f`
### params ok
### params-dropped no too many arguments
### part-above-a-name ok
### partial-lev ok
### pass-on ok
### passed-fixity no fixity
### path-through-a-refused-block no the block `O` was refused
### pattern ok
### pattern-ahead no further down
### plain ok
### plain-line-ends-with-its-section no not in scope
### plain-line-in-a-section ok
### plain-line-in-a-section-hides-nothing no another name
### plain-name-brought-back ok
### plain-then-applied-alias no further down
### plain-then-pub ok
### ports-form ok
### ports-form-covered no another name
### ports-form-data ok
### ports-form-field-like-a-line ok
### ports-form-line ok
### prelude-beside-a-module-in-each-opening ok
### prelude-hidden-by-a-line no not in scope
### prelude-hidden-since no it is a block
### prelude-name ok
### prelude-name-leading ok
### prelude-stays-hidden no it is a block
### prelude-under-two no not in scope
### prelude-under-two-aliases no it is a module
### prelude-until-the-second-line no not in scope
### prim no built-in
### prim-stays no not a constructor
### priv-param ok
### private no private
### private-applied-leaf-is-no-row ok
### private-block no private
### private-set-by-paths ok
### private-set-outside no private
### private-set-stays no private
### private-set-under-terms ok
### private-type-and-its-block no even in a private block
### pub-con-order ok
### pub-constructors-beside-the-headers ok
### pub-dropped no another name
### pub-in-anon no takes no
### pub-member no member
### pub-own-con no another name
### pub-row-twice no another name
### pub-set-in-a-section-of-a-block no take `pub` off
### pub-terms no cannot pass it on
### pub-then-decl no already
### pub-through no cannot pass it on
### read-below-a-refused-line no `nope` is not
### read-below-an-alias no further down
### rec-open ok
### refused-alias-again no `nope` is not
### refused-head-parts no `Nope` is not
### refused-instance no `nope` is not
### refused-open-then-declared no not in scope
### refused-parts no built-in
### refused-under-a-sections-line no was not admitted
### renamed-to-its-head no further down
### renamed-to-the-name-it-came-through ok
### restated-above-a-line-that-waits ok
### restated-beside-a-block no another name
### restated-in-a-blocks-section ok
### restated-in-two-sections ok
### ring no further down
### same-inner ok
### same-instance-again ok
### same-operator-other-fixity no another name
### same-twice ok
### same-type-constructor no another name
### section-above-a-block no another name
### section-above-a-line-that-shares ok
### section-alias-over-block no another name
### section-between-openings no another name
### section-line-above-a-declaration no is taken
### section-line-above-a-line-of-its-block no is taken
### section-line-above-a-line-of-the-file ok
### section-line-in-a-block-above-a-line-of-the-file no is taken
### section-new ok
### section-plain-new no another name
### section-two-kinds no further down
### set no where no parameters stand
### set-below-its-block ok
### set-in-a-bare-section-under-terms no into the block
### set-in-a-plain-inner-block no where no parameters stand
### set-in-a-section-of-a-block no into the block
### set-of-a-block-in-a-section no where no parameters stand
### set-under-levels no where no parameters stand
### set-under-nothing ok
### set-under-terms no `from X t use f`
### set-under-the-files-line no where no parameters stand
### share-ends no `T
### share-in-block ok
### shared-above-a-line ok
### shared-above-an-outer-line no several data types
### shared-above-its-type-in-a-mutual-block ok
### shared-above-the-files-line ok
### shared-again ok
### shared-below-a-section no another name
### shared-below-a-sections-line ok
### shared-beside-an-alias ok
### shared-fixity-above ok
### shared-in-a-blocks-section-one-fixity no share a fixity
### shared-in-a-section-one-fixity no share a fixity
### shared-name-is-the-files no already
### shared-stays ok
### shared-under-an-applied-line ok
### skip no `Nope` is not
### staged ok
### star-above-a-block no further down
### star-above-a-line ok
### star-beside-a-block ok
### terms-given-anew ok
### terms-left-at-a-child no not given them all
### terms-left-at-a-row no not given them all
### terms-left-behind-a-facade no not given them all
### terms-left-by-a-header-line no not given them all
### terms-of-a-row-stay no arguments already
### terms-wanted-by-a-row no not given them all
### through-a-block-that-a-line-brought ok
### through-a-childs-name ok
### through-its-own-name ok
### twice no again
### twice-apart no where it was first opened
### twice-applied no takes 0 explicit
### twice-bare no not in scope
### twice-by-a-line no further down
### two-dots ok
### two-dots2 ok
### two-fixities no fixity
### two-of-one-type ok
### two-sections ok
### two-steps ok
### two-steps-keep-a-block-private no private
### two-steps-show-nothing-private no is private
### two-steps-too-many-levels no 2 given
### type-above-its-blocks-alias no further down
### type-beside-outer-block no no field
### type-in-its-block ok
### type-inside no no constructor
### type-of-a-child ok
### type-of-an-open-block ok
### type-over-block-hides no has no
### type-under-a-block-skips-nothing no no constructor
### unfold-below no further down
### unfold-block-below no further down
### unfold-by-an-outer-block no is not a definition that can be named
### unfold-itself-bare no to unfold the file's `q`, write `package.L.A.q`
### unfold-itself-by-its-block no cannot unfold itself
### unfold-line ok
### unfold-row ok
### unfold-the-files-of-that-name ok
### unfold-through ok
### unfolding-by-a-row-of-a-private-block no `unfolding L.B.G.v`
### unfolding-by-its-own-path no `unfolding L.B.O.I.f`
### unfolding-by-the-name-of-a-blocks-line no `unfolding fu`
### unread-fixities-do-not-clash ok
### unread-fixities-one-by-one ok
### use-covered no member of the type
### use-covered-module no member of the type
### use-far-member ok
### use-itself ok
### used-above-a-line-that-shares ok
### value-through-its-own-name ok
### veil ok
### where ok
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Named blocks in the scope check: names, tables, lines, types beside a block, and applying (docs/elaborator/s3-scope-and-resolution.md).
/// All that is said against the modules; empty if they are accepted.
/// What all cases share, then each case: `### name ok` or `### name no words`, and its modules below `L`, each behind `== name`.
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A
== A.Bag
== A.Bag
== A.K
== A.K
== A.K
== A.K
== A.K
== A.K
== A.K
== A.K
== A.K
== A.K
== A.K
== A.K
== A.K
== A.K
== A.T
== A.T
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== B
== C
== C
== C
== F
== F
== F
== F
== F
== F
== F.P
== F.Q
== J
== J
== J
== J
== J
== J
== J
== K
== K
== K
== K
== K
== K
== K
== K
== K
== K
== K
== K
== K
== K
== K
== K
== K
== K
== K
== K
== K
== K
== K
== K.Dec
== K.T
== K.T
== K.T
== K.T
== K.T
== K.T
== K.T
== K.T
== K.T
== K.T
== M
== M
== M
== M
== M
== M
== M
== M
== M
== M
== M
== M
== M
== M
== M
== M
== M
== M
== M
== M
== M
== M
== M
== M
== M
== M
== M
== Nat
== P
== P
== P
== P.Nat
== S
== S
== S
== S
== S
== S
== S
== S
== S
== S
== S
== S
== S
== S
== S
== S
== S
== T
== T
== T
== T
== T
== T
== T
== T
== T
== T
== T
== T
== T
== T
== T
== T
== T
== T
== T.D
== T.D
== T.D
== T.D
== T.D
== T.D
== T.E
== T.K
== V
== V
== V
== Vec
== Vec
a + b = a
a + b = a
a : Bx
a : F
a : Fin (s z)
a : Id N M.f z
a : Id N vv z
a : L.O.N → L.O.N
a : L.O.N → L.O.N
a : N
a : N
a : N → N
a : S
a : X.C
a : ⊥ → Dec ⊥
a = C.blue
a = Dec.yes
a = Dn.g
a = e ∷ e ∷ e
a = L.F.D.g
a = L.F.Up.D.g
a = refl
a = refl
a = search only L.A.X.xs
a = search only Q.xs
a = search only X.xs
a = Up.D.g
a = X.z
a = z
a = z
abbrev a : Bx
abbrev a : Bx
abbrev f : N
abbrev f : N
abbrev get : (A : Type 0) ⦃d : Box A⦄ → A
abbrev one : N
abbrev pub D : Type 0
abbrev pub e : L.O.N
abbrev pub f : R
abbrev pub get : ⦃c : C⦄ → N
abbrev pub m : N
abbrev pub m : N
abbrev pub n : L.O.N
abbrev pub op : N → N
abbrev pub T : R
abbrev pub T : Type (u + 1)
abbrev pub T : Type (u + 1)
abbrev pub X : N
abbrev pub Y : N
abbrev r : R
b : B.U
b : Fin (N.s N.z)
b : Id N k (s z)
b : L.O.N
b : N
b : N
b : N
b : T → N
b : Up.E.U
b = K.k
b = K.k
b = K.k z
b = L.O.z
b = refl
b = T.f
b = Up.E.u
b = X.z
b = z
c : N
c = a
c = T.lt
const CASES: &str = r"== O
d : N
D = A
d = z
data A : Type 0 where
data A : Type 0 where
data Any : Type 1 where
data B : Type 0 where
data B : Type 0 where
data B : Type 0 where
data D : Type 0 where
data D : Type 0 where
data D : Type 0 where
data D : Type 0 where
data D : Type 0 where
data Dec : Type 0 where
data Dec : Type 0 where
data Dec : Type 0 where
data E : Type 0 where
data L : Type 0 where
data L : Type 0 where
data L : Type 0 where
data Li : Type 0 where
data Li : Type 0 where
data Li : Type 0 where
data M : Type 0 where
data P : Type 0 where
data P : Type 0 where
data P : Type 0 where
data Q : Type 0 where
data R : Type 0 where
data S : Type 0 where
data T : Type 0 where
data T : Type 0 where
data T : Type 0 where
data T : Type 0 where
data T : Type 0 where
data T : Type 0 where
data T : Type 0 where
data T : Type 0 where
data T : Type 0 where
data T : Type 0 where
data U : Type 0 where
data U : Type 0 where
data U : Type 0 where
data Unit : Type 0 where
data W : Type 0 where
e : B
e : X.C
e = n
e = n
e = X.t
e = X.t
e2 : B
e2 = t
ev : N
ev = X.ev z z
f : L.O.N
f : N
f : N
f : N
f : N
f : N
f : N
f : P → P
f : R → N
f : S → S
f : T → T
f = L.O.z
f = n
f = n
f = n
f = n
f = n
f = n
f = n
f = n
f = N.e
f = record { f = z }
f = Type 0
f = Type 0
f = X
f = X.f z z
f = z
f = z
f = z
f = z
f = z
f = z
f = z
f = z
f = z
f = z
f = z
f = z
f = z
f = z
f = z
f a _ = a
f p = p + p + p
f r = g where
f s = q s s
f t = t ∷ t ∷ t
fn each_case_gets_its_verdict_with_a_cache_and_without() {
fn refusals(modules: Vec<(String, String)>, dir: Option<std::path::PathBuf>) -> String {
from A use f
from B use a
from B use Y
from B use Y
from B use z
from B use ◌+◌
from B use ◌+◌
from B use ◌∷◌
from D use D
from K z use k
from L.A use Bx, bx, i
from L.A use f
from L.A use Fin, z
from L.A use R, x
from L.A use T
from L.A use T
from L.A use X, Y
from L.A z use Li, K, nil, one
from L.A.V {0} use U
from L.A.X (s z) use m
from L.A.X N use T, idf
from L.A.X use g
from L.A.X use T, c, R
from L.A.X use uno
from L.A.X z use g
from L.A.X z use p
from L.A.X {0, 0} use T as T0
from L.A.X {0} use T
from L.A.Y.X z (s z) use q, r
from L.B use M
from L.B use M
from L.B use T, nil
from L.B use vv
from L.B z use f
from L.C use get
from L.F.Up.D use g
from L.J use T
from L.J use T
from L.K use E, z
from L.K use R, f
from L.M L.O.z use z
from L.M L.O.z use ◌∷◌
from L.M N use mk
from L.M N.z use s as c
from L.M S use ◌∷◌
from L.M S use ◌∷◌
from L.M S use ◌∷◌
from L.M use C, i
from L.M use C, i, i as k
from L.M y use e as q
from L.M y use e as q
from L.M z use op as ⟨◌⟩
from L.O use N
from L.O use N
from L.O use N
from L.O use N
from L.O use N
from L.O use N
from L.O use N
from L.O use N
from L.O use N
from L.O use N
from L.O use N
from L.O use N
from L.O use N
from L.O use N
from L.O use N
from L.O use N
from L.O use N
from L.O use N as Dec
from L.O use N as M, Box
from L.O use N, Box
from L.O use N, Box
from L.O use N, s
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z
from L.O use N, z as c
from L.O use N, z as c
from L.O use N, z as f, s
from L.O use N, z as one
from L.O use N, z as q
from L.O use N, z as q
from L.O use N, z as q
from L.O use N, z as q
from L.O use N, z as q
from L.O use N, z, Box
from L.O use N, z, Box
from L.O use N, z, Box
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s
from L.O use N, z, s as P
from L.O use N, z, s, one
from L.O use s
from L.O use z
from L.O use z
from L.O use z
from L.S use S, c, ◌∷◌
from L.S use S, e, ◌∷◌
from L.S use S, e, ◌∷◌
from L.S use S, e, ◌∷◌
from L.S use S, ◌∷◌
from L.S use S, ◌∷◌
from L.S use S, ◌∷◌
from L.S use S, ◌∷◌
from L.S use S, ◌∷◌ as q
from L.S use T, ◌∷◌ as q, t as q
from L.S use ◌∷◌
from L.S use ◌∷◌
from L.S use ◌∷◌
from L.S use ◌∷◌
from L.S use ◌∷◌
from L.S use ◌∷◌
from L.S use ◌∷◌ as q
from L.T use ◌∷◌
from L.V use T
from M.In z use k
from N use z as y
from P use S
from Q use Y
from T use T
from Up use B.g
from Up.D.Q {0, 0} use f
from Up.Map {0} use g
from V {0} use U
from W z use f
from W.X z use p
from X (s z) use g
from X use *
from X use C
from X use c
from X use f
from X use i1
from X use nil
from X use P, q
from X use P, q as ◌+◌
from X use r
from X use T, c
from X use T, d as c
from X use two
from X use uno
from X use V, nil, one
from X use ◌+◌
from X z use f
from X z use rs
from X {0} N use T
from X {0} use T
from X.E use c
from X.R use f
from X.T use z as tz
from XY use d as cc
from Y use f
from Y use F, f
from Y use F, z
from Y use i
from Y use i
from Y use s as c
from Y use T
from Y use T
from Y use w as c
from Y use X
from Y z use y
from Y.X z (s z) use r
from Z use k
from Z use Y
from Z use z
g (s n) = n
g : N
g : N
g : N
g : N
g : N → N
g : N → N
g : S → S
g = n
g = n
g = n
g = n
g = n
g = n
g = X.f
g = X.f z
g = X.f z
g = z
g = z
g = z
g _ = z
g t = t ∷ t ∷ t
g X.two = z
g z = z
get : ⦃c : C⦄ → N
get : ⦃c : C⦄ → N
get : ⦃c : C⦄ → N
get : ⦃c : C⦄ → N
get : ⦃c : C⦄ → N
get : ⦃c : C⦄ → N
get : ⦃c : C⦄ → N
get : ⦃c : C⦄ → N
get : ⦃c : C⦄ → N
get : ⦃c : C⦄ → N
get : ⦃c : C⦄ → N
get : ⦃c : C⦄ → N
get : ⦃c : C⦄ → N
get : ⦃c : C⦄ → N
get : ⦃c : C⦄ → N
get : ⦃i : C⦄ → N
get A ⦃d⦄ = d.it
get ⦃c⦄ = c.v
get ⦃c⦄ = c.v
get ⦃c⦄ = c.v
get ⦃c⦄ = c.v
get ⦃c⦄ = c.v
get ⦃c⦄ = c.v
get ⦃c⦄ = c.v
get ⦃c⦄ = c.v
get ⦃c⦄ = c.v
get ⦃c⦄ = c.v
get ⦃c⦄ = c.v
get ⦃c⦄ = c.v
get ⦃c⦄ = c.v
get ⦃c⦄ = c.v
get ⦃c⦄ = c.v
get ⦃c⦄ = c.v
get ⦃i⦄ = i.v
h : Id N (L.A.X.f z z) z
h : Id N (X.f N (X.c z)) (s z)
h : Id N (X.f z (s z)) (s z)
h : Id N (X.g N (record { x = z; y = s z })) (s z)
h : Id N (X.g z) (s (s z))
h : Id N (Y.X.r z (s z)) z
h : Id N (Y.y z) (X.f z z)
h : Id N (z X.+ z) z
h : Id N f z
h : Id N f z
h : Id N f z
h : Id N I.v z
h : Id N k (s z)
h : Id N L.A.T.k z
h : Id N L.A.X.f (s (s z))
h : Id N M.f z
h : Id N N.two (N.s (s z))
h : Id N one N.z
h : Id N one z
h : Id N W.f X.f
h : Id N X.f Y
h : Id N X.f Y
h : Id N X.g (s z)
h : Id N X.m z
h : Id N X.X.f X.g
h : Id N Y.u (s z)
h : Id T (T.flip T.a) T.b
h : L.O.N
h : L.O.N
h : L.O.N
h : L.O.N
h : N
h : N
h : N
h : N
h : N
h : N
h : N
h : N
h : N
h : N
h : N
h : N
h : N
h : N
h : N → N
h : P z
h : package.Prim.⊥
h : R → N
h : R → Type 0
h : T
h : T
h : T
h : T
h : T → N
h : T → N
h : Type u → T
h : Type u → X.T
h : X.E
h : X.N
h : XY.D
h = c
h = f
h = f
h = K.k
h = L.A.T.c
h = L.A.W.X.a
h = L.A.X.f
h = L.A.X.v
h = L.A.X.v
h = L.A.X.z
h = M.N2.one
h = M.N2.one
h = Q.k
h = R.p
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = refl
h = search rs
h = T.a z
h = T.c
h = T.c
h = T.one
h = uno
h = x
h = X.cc
h = X.f
h = X.f
h = X.f
h = X.one
h = z
h = z
h = z + z
h _ = z
h A = A
h A = A
h t = T.f t
h two = z
h X = X.f
h1 : Id N X.p a
h1 : P a
h1 = refl
h1 = search rs
h2 : Id N (W.X.r (s z)) z
h2 : Id N (z + z + s z) (s z)
h2 : Id N g (s (s (s z)))
h2 : Id N L.A.Y.f X
h2 : Id N X.f (s z)
h2 : Id N y (X.g z)
h2 : N
h2 : N
h2 : T → N
h2 : U
h2 : X.N
h2 : X.T N
h2 = L.A.X.one
h2 = N
h2 = refl
h2 = refl
h2 = refl
h2 = refl
h2 = refl
h2 = refl
h2 = T.a
h2 = X.k
h2 = X.T.c z
h2 = Y.uno
h3 (X.c n) = n
h3 : Id N r z
h3 : Id N W.f (s z)
h3 : X.T N → N
h3 = refl
h3 = refl
h3 X.z = z
h4 : Id N (W.Z.q2 z) (s z)
h4 : X.R N → N
h4 = refl
h4 = X.R.x
h5 : Id N (Y.Z.q2 z z) (s z)
h5 : T N
h5 = c z
h5 = refl
h6 : T N
h6 = tz
i = record { v = z }
i = record { v = z }
i = record { v = z }
i = record { v = z }
i = record { v = z }
i = record { v = z }
i = record { v = z }
i = record { v = z }
i = z
i = z
i = z
i = z
i = z
i = z
i = z
i = z
i = z
i = z
infixl 5 ◌∷◌
infixl 5 ◌∷◌
infixl 5 ◌∷◌
infixl 5 ◌∷◌
infixl 5 ◌∷◌
infixl 5 ◌∷◌
infixl 5 ◌∷◌
infixl 5 ◌∷◌
infixl 5 ◌∷◌
infixl 5 ◌∷◌
infixl 5 ◌∷◌
infixl 5 ◌∷◌
infixl 5 ◌∷◌
infixl 5 ◌∷◌
infixl 6 ◌+◌
infixl 6 ◌+◌
infixr 5 ◌+◌
infixr 5 ◌∷◌
infixr 5 ◌∷◌
infixr 5 ◌∷◌
infixr 5 ◌∷◌
infixr 5 ◌∷◌
infixr 5 ◌∷◌
infixr 5 ◌∷◌
infixr 5 ◌∷◌
infixr 5 ◌∷◌
infixr 5 ◌∷◌
infixr 5 ◌∷◌
infixr 5 ◌∷◌
instance abbrev i : N
instance abbrev i : N
instance abbrev i : N
instance abbrev i : N
instance abbrev pub i : C
instance abbrev pub i : N
instance abbrev pub i : N
instance abbrev pub i : N
instance abbrev pub i : N
instance abbrev pub i : N
instance abbrev pub i : N
instance i : C
instance i : C
instance i : C
instance i : C
instance pub i : C
instance pub i : C
instance pub i : C
it = n
k (c n) = n
k : D
k : Id N (W.g (s z)) z
k : Id N f z
k : Id N f z
k : Id N g (s (s z))
k : Id N g (s X.f)
k : Id N m z
k : Id N p z
k : Id N q (s (s z))
k : Id N X.f z
k : Id T (T.flip T.a) T.b
k : L.A.D
k : L.A.X.V
k : Li
k : M.N2 → L.O.N
K : N
k : N
k : N
k : T
k : T
k : T N → N
k : T → N
k : X.N
k = a
k = c
k = idf z
K = k
k = L.A.c
k = L.A.nil
k = M.N2.g
k = N
k = nil
k = refl
k = refl
k = refl
k = refl
k = refl
k = refl
k = refl
k = refl
k = refl
k = refl
k = T.f
k = Type 0
k = uno
k = z
k = z
k = z
k = z
k = z
k = z
k = z
k = z
k = z
k = z
k = z
k T.z = z
k0 : T0
k0 = N
k1 : Id N r z
k1 = refl
k2 : Id N (L.A.X.f z) (s z)
k2 : Id N (W.AA.X.f (s z)) (s z)
k2 : Id N (W.X.r (s z)) z
k2 : Id N F.X.p z
k2 : Id N L.A.X.f z
k2 : Id N L.A.X.m z
k2 : Id T L.A.T.t L.A.T.b
k2 : K
k2 : R N
k2 : U
k2 = N
k2 = one
k2 = record { x = z }
k2 = refl
k2 = refl
k2 = refl
k2 = refl
k2 = refl
k2 = refl
k2 = refl
k3 : Id N (W.Z.q2 z) (s z)
k3 : R N → N
k3 = R.x
k3 = refl
k4 : Id N (L.A.X.p z) z
k4 = refl
l0 = p a
len = n
len _ = n
lt = z
lt = z
m = a
m = a
m = a
M = z
mod _ (a : A) where
mod _ (a : N) where
mod _ (a : N) where
mod _ (a : N) where
mod _ (a : N) where
mod _ (a : Nope) where
mod _ (c : N) where
mod _ (k : N) where
mod _ (m : L.O.N) where
mod _ (m : Q.T) where
mod _ (n : L.O.N) where
mod _ (n : L.O.N) where
mod _ (n : L.O.N) where
mod _ (n : L.O.N) where
mod _ (n : L.O.N) where
mod _ (n : L.O.N) where
mod _ (n : L.O.N) where
mod _ (n : L.O.N) where
mod _ (n : L.O.N) where
mod _ (n : L.O.N) where
mod _ (n : N) where
mod _ (n : N) where
mod _ (n : N) where
mod _ (n : N) where
mod _ (n : N) where
mod _ (n : N) where
mod _ (n : N) where
mod _ (n : N) where
mod _ (n : N) where
mod _ (n : N) where
mod _ (n : N) where
mod _ (n : T) where
mod _ (n : Type 0) where
mod _ (q : N) where
mod _ (T : Type 0) where
mod _ (T : Type 0) where
mod _ where
mod _ where
mod _ where
mod _ where
mod A (a : N) where
mod A (a : N) where
mod A (a : N) where
mod A (a : N) where
mod A (a : N) where
mod A (a : N) where
mod A (b : N) where
mod A (b : N) where
mod A (n : L.O.N) where
mod A (n : L.O.N) where
mod A (n : L.O.N) where
mod A (n : N) where
mod A (n : N) where
mod A (n : N) where
mod A (q : N) where
mod A (q : N) where
mod A where
mod A {u} where
mod A {u} where
mod A {w} where
mod B (n : N) where
mod B where
mod B where
mod B where
mod B where
mod B where
mod B where
mod B where
mod B where
mod B where
mod B where
mod B where
mod B where
mod B where
mod B where
mod B where
mod B where
mod B where
mod B where
mod Bag
mod Bag
mod D (n : N) where
mod D (n : N) where
mod D (n : N) where
mod D (n : N) where
mod D (n : N) where
mod D {l k} (v : N) where
mod Dec where
mod Discrete where
mod F (n : N) where
mod F (n : N) where
mod F where
mod f where
mod h where
mod h where
mod h where
mod Hid (v : N) where
mod I where
mod Id where
mod K
mod K
mod K
mod K
mod K
mod K
mod K
mod K
mod K
mod K
mod K
mod K
mod K
mod K (a : N) where
mod K where
mod K where
mod K where
mod K where
mod K where
mod K {l k} where
mod M (a : N) where
mod M (a : N) where
mod M (a : N) where
mod M (a : N) where
mod M (A : Type 0) where
mod M (m : N) where
mod M (n : L.O.N) where
mod M (n : L.O.N) where
mod M (n : L.O.N) where
mod M (n : L.O.N) where
mod M (n : L.O.N) where
mod M (n : L.O.N) where
mod M (n : L.O.N) where
mod M (n : L.O.N) where
mod M (n : L.O.N) where
mod M (n : L.O.N) where
mod M (n : L.O.N) where
mod M (n : L.O.N) where
mod M (n : N) where
mod M (n : N) where
mod M (X : Type 0) where
mod M (X : Type 0) where
mod M (X : Type 0) where
mod M (X : Type 0) where
mod M (X : Type 0) where
mod M where
mod M where
mod M where
mod M where
mod M where
mod M where
mod N where
mod O where
mod O where
mod P (A : Type 0) where
mod P (n : N) where
mod P (n : N) where
mod P where
mod P where
mod P where
mod Prim where
mod Prim where
mod Prim where
mod Prim where
mod Q (n : N) where
mod Q (N : Type 0) where
mod Q where
mod Q where
mod Q where
mod Q where
mod Q where
mod Q where
mod Q where
mod Q where
mod Q where
mod Q where
mod Q where
mod Q where
mod R where
mod R where
mod R where
mod S where
mod S where
mod S where
mod S where
mod S where
mod T
mod T
mod T (n : L.O.N) where
mod T (n : N) where
mod T (n : N) where
mod T (n : N) where
mod T (n : N) where
mod T (n : N) where
mod T (n : N) where
mod T (n : N) where
mod T (o : N) where
mod T (o : N) where
mod T (o : N) where
mod T (o : N) where
mod T (u : N) where
mod T where
mod T where
mod T where
mod T where
mod T where
mod T where
mod T where
mod T where
mod T where
mod T where
mod T where
mod T where
mod T where
mod T where
mod T where
mod T where
mod T where
mod T where
mod T {l} where
mod U where
mod U where
mod U where
mod V where
mod V where
mod V where
mod V where
mod V where
mod V {u} where
mod V {u} where
mod Vec (A : Type 0) where
mod Vec (n : N) where
mod Vec (n : N) where
mod W (a : N) where
mod W (a : N) where
mod W (m : N) where
mod W (p : N) where
mod W where
mod W where
mod W where
mod W where
mod W where
mod W where
mod W where
mod W where
mod W where
mod W where
mod W where
mod W where
mod W where
mod W where
mod W {v} where
mod X (a : L.O.N) where
mod X (a : N) where
mod X (a : N) where
mod X (a : Nope) where
mod X (a : Nope) where
mod X (a : P) where
mod X (a : z z) where
mod X (b : N) where
mod X (b : N) where
mod X (B : Type 0) where
mod X (k : N) where
mod X (k : Nope) where
mod X (n : N) where
mod X (n : N) where
mod X (n : N) where
mod X (n : N) where
mod X (q : N) where
mod X (q : N) where
mod X (q : N) where
mod X (q : N) where
mod X (q : N) where
mod X (q : N) where
mod X (q : z z) where
mod X (x : _) where
mod X a where
mod X q where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod X where
mod x where
mod XY where
mod Y (a : N) where
mod Y (a : N) where
mod Y (a : N) where
mod Y (a : N) where
mod Y (A : Type 0) where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y where
mod Y {u} (A : Type u) where
mod Y {u} where
mod Y ⦃p : N⦄ where
mod Y ⦃p : N⦄ where
mod Y ⦃p : N⦄ where
mod Y ⦃p : N⦄ where
mod Z (n : N) where
mod Z (n : N) where
mod Z where
mod Z where
mod Z where
mod Z where
mod Z where
mod Z where
mod Z where
mod Z where
mod Z where
mod Z where
mod Z where
mod Z where
mod Z where
mod Z where
mod Z where
mutual
n = L.O.z
one = L.O.z
one = s z
one = z
op : N
op = z
op a = m
open r use x
pub c : N
pub data Bag : Type 0 where
pub data Bag : Type 0 where
pub data Bx : Type 0 where
pub data Bx : Type 0 where
pub data Bx : Type 0 where
pub data Bx : Type 0 where
pub data Bx : Type 0 where
pub data Bx : Type 0 where
pub data Bx : Type 0 where
pub data Bx : Type 0 where
pub data Bx : Type 0 where
pub data Bx : Type 0 where
pub data D : Type 0 where
pub data D : Type 0 where
pub data D : Type 0 where
pub data E : Type 0 where
pub data E : Type 0 where
pub data E : Type 0 where
pub data E : Type 0 where
pub data E : Type 0 where
pub data E : Type 0 where
pub data K : Type 0 where
pub data Li : Type 0 where
pub data Li : Type 0 where
pub data N : Type 0 where
pub data N : Type 0 where
pub data P : N → Type 0 where
pub data P : N → Type 0 where
pub data Q : Type 0 where
pub data S : Type 0 where
pub data S : Type 0 where
pub data S : Type 0 where
pub data S : Type 0 where
pub data S : Type 0 where
pub data S : Type 0 where
pub data S : Type 0 where
pub data S : Type 0 where
pub data S : Type 0 where
pub data S : Type 0 where
pub data S : Type 0 where
pub data S : Type 0 where
pub data S : Type 0 where
pub data S : Type 0 where
pub data S : Type 0 where
pub data S : Type 0 where
pub data S : Type 0 where
pub data S : Type 0 where
pub data S : Type 0 where
pub data T : Type 0 where
pub data T : Type 0 where
pub data T : Type 0 where
pub data T : Type 0 where
pub data T : Type 0 where
pub data T : Type 0 where
pub data T : Type 0 where
pub data T : Type 0 where
pub data T : Type 0 where
pub data T : Type 0 where
pub data T : Type 0 where
pub data T : Type 0 where
pub data T : Type 0 where
pub data T : Type 0 where
pub data T : Type 0 where
pub data T : Type 0 where
pub data T : Type 0 where
pub data T : Type 0 where
pub data T : Type 0 where
pub data U : Type 0 where
pub data U : Type 0 where
pub data U : Type 0 where
pub data U : Type 0 where
pub data U : Type 0 where
pub data Vec : Type 0 where
pub data Vec : Type 0 where
pub data X : Type 0 where
pub e : L.O.N
pub f : L.O.N
pub f : L.O.N
pub f : N
pub f : N
pub f : N
pub f : N
pub f : N
pub f : N
pub f : N
pub f : N
pub f : N
pub f : N
pub f : N
pub f : N
pub f : N
pub f : N
pub f : N
pub f : Type 0
pub f : Type 1
pub f : Type 1
pub f : {A : Type l} {B : Type k} → A → B → A
pub from At use f
pub from At use g
pub from F use Fin, z, s
pub from K use *
pub from L.A .. use X.g
pub from L.A.X .. use f
pub from L.K use T
pub from L.M z use m
pub from L.O use N, z as c
pub from L.O use one as f
pub from L.O use s
pub from L.O use z
pub from P use *
pub from P use v as vv
pub from Q use *
pub from Q use Q
pub from T use T
pub from T use T
pub from T use T
pub from Up.Map z use g
pub from X use f
pub from X use f
pub from X use f
pub from X use k
pub from Y use R, R.x
pub from Y use s
pub from Y use z
pub g : L.O.N
pub g : N
pub g : N
pub g : N
pub g : N
pub g : N
pub g : N
pub g : N
pub it : L.O.N
pub k : N
pub k : N
pub k : N
pub k : N
pub k : N
pub k : N
pub k : N
pub k : N
pub k : N
pub k : N
pub k : Type 1
pub l0 : P a
pub len : N
pub len : Vec → N
pub lt : N
pub lt : N
pub M : N
pub m : N
pub mod At where
pub mod At where
pub mod B where
pub mod D
pub mod D
pub mod D
pub mod D
pub mod D
pub mod D
pub mod D where
pub mod Dec
pub mod E
pub mod G where
pub mod K
pub mod K
pub mod K where
pub mod M where
pub mod M where
pub mod M where
pub mod Map (v : N) where
pub mod Map {k} (V : Type k) where
pub mod Map {l} (V : Type l) (v : N) where
pub mod Map {l} where
pub mod N where
pub mod Nat
pub mod O where
pub mod P
pub mod Q
pub mod Q where
pub mod Q where
pub mod T
pub mod T
pub mod T
pub mod T
pub mod T
pub mod T
pub mod T
pub mod T
pub mod T
pub mod T
pub mod T where
pub mod T where
pub mod T where
pub mod T where
pub mod T where
pub mod T where
pub mod T where
pub mod T where
pub mod T where
pub mod V {u} where
pub mod W where
pub mod W where
pub mod X (a : N) where
pub mod X (A : Type 0) where
pub mod X (A : Type 0) where
pub mod X (b : N) where
pub mod X (b : N) where
pub mod X (b : N) where
pub mod X (k : N) where
pub mod X (k : N) where
pub mod X (n : N) where
pub mod X (n : N) where
pub mod X where
pub mod X where
pub mod X where
pub mod X where
pub mod X where
pub mod X where
pub mod X where
pub mod X where
pub mod X where
pub mod X where
pub mod X where
pub mod X where
pub mod X where
pub mod X where
pub mod X where
pub mod X where
pub mod X where
pub mod X where
pub mod X where
pub mod X where
pub mod X {u} (A : Type u) where
pub mod X {v} where
pub mod Y (a : N) where
pub mod Y where
pub mod Y where
pub mod Y where
pub mod Y where
pub mod Y ⦃p : N⦄ where
pub mod Y ⦃p : N⦄ where
pub mod Y ⦃p : N⦄ where
pub mod Y ⦃p : N⦄ where
pub mod Y ⦃p : N⦄ where
pub mod Y ⦃p : N⦄ where
pub one : L.O.N
pub record Box (A : Type 0) : Type 0 where
pub record C : Type 0 where
pub record C : Type 0 where
pub record C : Type 0 where
pub record C : Type 0 where
pub record C : Type 0 where
pub record C : Type 0 where
pub record C : Type 0 where
pub record C : Type 0 where
pub record C : Type 0 where
pub record C : Type 0 where
pub record C : Type 0 where
pub record C : Type 0 where
pub record K : Type 0 where
pub record K : Type 0 where
pub record M : Type 0 where
pub record M : Type 0 where
pub record M : Type 0 where
pub record M : Type 0 where
pub record M : Type 0 where
pub record O : Type 0 where
pub record R : Type 0 where
pub record R : Type 0 where
pub record R : Type 0 where
pub record R : Type 0 where
pub record R : Type 0 where
pub record R : Type 0 where
pub record R : Type 0 where
pub record R : Type 0 where
pub record R : Type 0 where
pub record R : Type 0 where
pub record T : Type 0 where
pub record T : Type 0 where
pub record T : Type 0 where
pub record T : Type 0 where
pub record T : Type 0 where
pub record T : Type 0 where
pub record T : Type 0 where
pub record T : Type 0 where
pub record T : Type 0 where
pub record U : Type 0 where
pub ruleset rs = (X.lem)
pub size : Bag → N
pub t : N
pub use H z as W
pub use L.A .. as AA
pub use L.K {l, k} as Q
pub use L.T n as Up
pub use L.T z as Up
pub use L.T z as Up
pub use L.T.B
pub use Up.D
pub V : L.O.N
pub v : N
pub X : R
pub z : L.O.N
pub ◌+◌ : N → N → N
pub ◌+◌ : N → N → N
q : N
q : N
q : N
q : N
q : Type 1
q : Type 1
q = Type 0
q = Type 0
q = z
q = z
q = z
q = z
r : Box N
r : R
r = record { f = s z }
r = record { it = z }
r = record { x = z }
record C : Type 0 where
record C : Type 0 where
record C : Type 0 where
record C : Type 0 where
record C : Type 0 where
record M : Type 0 where
record Q : Type 0 where
record Q : Type 0 where
record R : Type 0 where
record R : Type 0 where
record R : Type 0 where
record R : Type 0 where
record R : Type 0 where
record R : Type 0 where
record R : Type 0 where
record S : Type 0 where
record T : Type 0 where
record Z : Type 0 where
record Z : Type 0 where
size _ = z
t : D
t : F
t : F.P (s z)
t : Id Bx a (bx (s z))
t : Id Bx a (bx (s z))
t : Id N S.O.h S.M.h
t : L.O.N
t : N
t : N
t : N
t : N
t : N
t : N
t : N
t : N
t : N
t : P
t : P q
t : S
t = e ∷ e ∷ e
t = f
t = f
t = get
t = get
t = get
t = L.O.z
t = O.k
t = q
t = q
t = q
T = record { c = s z }
t = refl
t = refl
t = refl
t = search F.rs
t = search rs
T = Type u
T = Type u
t = u
t = W.X.a
t = Y.a
t = z
u : Id N (L.A.X.f z a) (X.f a)
u : Id N k (s z)
u : Id N X.w z
u : Id Q.Q Q.r Q.q
u : N
u : N
u : N
u : N
u : T
u : V
u = N.z
u = nil
u = O.one
u = refl
u = refl
u = refl
u = refl
u = T.a
u = T.a
u = z
unfoldable pub from X use f as fu
unfoldable pub one : N
unfolding I.v
unfolding L.A.T.k
unfolding x
unfolding X.f
unfolding X.w q
unfolding Y.u
use crate::session::{Cache, CheckOptions, MemoryModules, check_modules};
use K.R
use L.A z as F
use L.A z as F
use L.A.T
use L.A.T
use L.A.X
use L.A.X
use L.A.X
use L.A.X
use L.A.Y z as W
use L.B z as W
use L.F z as Up
use L.F.Up z as X
use L.K.T
use L.K.T
use L.K.T
use L.K.T
use L.K.T
use L.M b as W
use L.M f as tt
use L.M L.O.z as N
use L.M nope as T
use L.M y as q
use L.M y as q
use L.O
use L.O
use L.O
use L.O as N
use L.O as Q
use L.O.{N, z as q}
use L.O.{N, z, Box}
use L.O.{N, z}
use L.O.{N, z}
use L.O.{N, z}
use L.O.{N, z}
use L.O.{N}
use L.O.{N}
use L.O.{N}
use L.O.{N}
use L.O.{N}
use L.O.{N}
use L.O.{N}
use L.O.{N}
use L.O.{N}
use L.O.{N}
use L.O.{N}
use L.O.{N}
use L.O.{N}
use L.O.{N}
use L.O.{N}
use L.O.{N}
use L.O.{z}
use L.O.{z}
use L.O.{z}
use L.O.{z}
use L.P L.O.N as D
use L.T
use L.T
use L.T (s z) as Up
use L.T L.A.k as Up
use L.T L.O.z as T
use L.T z as Up
use L.T z as Up
use L.T z as Up
use L.T z as Up
use L.T z as Up
use L.T z as Up
use L.T {2} as Up
use L.V
use L.V {0} as Q
use L.Vec
use L.Vec
use P nope as Q
use P z as Y
use Up.D z as Dn
use Up.Hid as H
use Up.Map N z as M
use Up.Map {2, 1} (Type 0) as M
use X
use X as W
use X z as Q
use X z as W
use X z as W
use X.C
use X.Y
use Y as Q
use Y as T
use Y as X
use Y as X
use Y n as W
use Y z as W
use Y z as W
use Y {0} as W
use Z as T
v : N
v : Type 0
V = L.O.z
v = M.g
v = X.T.NoConfusion N X.a X.a refl
v = z
w : Id N x z
w : Li
w : X.V
w = nil
w = nil
w = refl
x : K
x : N
x : N
X : R
x = f z (Up.D.Q.f z z)
x = one
X = record { v = z }
X = record { v = z }
X = z
x = z
y : N
y : N
y : N
y : S
y : V
y = e
y = N.z
y = N.z
y = one
Y = s Y.f
y = z
z = n
}
}
