

























































                        "H.Below" => ("L.Round.Goals", Some("goal"), 2, 0),
                        "H.Face" => (2, at_the_first_plus(1)),
                        "H.Named" => ("L.Own.count", at_the_first_plus(0)),
                        "H.Other" => ("H.Goals", Some("goal"), 2, 1),
                        "L.Note.P" => LeafForm::Module,
                        _ => ("H.Goals", Some("goal"), 2, 0),
                        _ => ("L.Note.laws", crate::ast::Passes::same()),
                        _ => (2, at_the_first_plus(0)),
                        _ => LeafForm::Item,
                    "count ≡ zero",
                    "count-zero ≡ count-zero",
                    "H.Face.holds",
                    "L.Base.{ℕ}",
                    "L.Base.{◌≡◌}",
                    "L.Mon.{Mon}",
                    "L.Props.{ε, ◌·◌}",
                    "L.Twin",
                    "simp counts",
                    "Type 0",
                    "Type 0",
                    "Type 0",
                    "Up.count-zero ≡ Up.count-zero",
                    ("L.Note.P", crate::ast::Passes::same()),
                    ("L.Note.ε", crate::ast::Passes::same()),
                    ("L.Own.count", None, 2, 0),
                    ..UseLine::new("L.Own.holds", None, true, false, Span::default())
                    ..UseLine::new("L.Two.T", None, true, false, Span::default())
                    ..UseLine::new(path, None, true, false, Span::default())
                    ..UseLine::new(path, rename.map(nm), false, false, Span::default())
                    .collect(),
                    .into(),
                    .into(),
                    .map(|text| Stretch::at_the_margin(text, crate::span::Handle(0)))
                    .map(|text| Stretch::at_the_margin(text, crate::span::Handle(0)))
                    .map(|text| Stretch::at_the_margin(text, crate::span::Handle(0)))
                    .to_string(),
                    applied: Some((2, crate::ast::Passes::new(both_levels()))),
                    applied: Some((2, passes)),
                    applied: Some((names, at_the_first_plus(up))),
                    applied: Some(match name {
                    assert_eq!(m.levels_taken(holds), 1);
                    assert_eq!(m.levels_taken(in_a_block), 0);
                    false,
                    false,
                    false,
                    false,
                    form: Some(match path {
                    g.global_at(holds, at_the_first_plus(0), at)
                    GuestUse { applied, ..leaf }
                    let applied = Some((2, crate::ast::Passes::same()));
                    let holds = m.named("L.Own", &nm("Holds"))[0].global;
                    let in_a_block = m.named("L.Block", &nm("x"))[0].global;
                    match name {
                    match name {
                    None,
                    None,
                    Span::default(),
                    Span::default(),
                    TWIN,
                    }),
                    }),
                    },
                    },
                "  from lib.Note H use ◌⋆◌\n",
                "  from lib.Note K use ◌⋆◌\n  use lib.Props K\n  use lib.Props G as Props'\n",
                "" => format!("lib.{module}"),
                "(R.it r)",
                "\nfrom lib.Note nat use P.ε as ε''\n\np :",
                "\nfrom lib.Props (other G) use ε as ε', ε-left, ◌·◌ as ◌·'◌\n",
                "\nmod Use {a} {X : Type a} (G : Mon X) where\nfrom lib.Props {a} G use R, W, laws, twice, ε, ◌·◌\n",
                "L",
                "L.Block",
                "L.Twin",
                "L.Two",
                "mod _ {a} where\n  pub x : Type (a + 1)\n  x = Type a\n".to_string(),
                "mod F{k} (A B : Type 0) where\npub use lib.F{} (A → B) (B → A) as N\npub from N use T\n",
                "mod Twin {k} where\n\npub data T : Type 0 where\n  c : T\n  n : T → T\n\npub data U : Type 0 where\n  c : U\n".to_string(),
                "mod Two {a b} where\n\nabbrev pub T : Type ((a ⊔ b) + 1)\nT = Type (a ⊔ b)\n".to_string(),
                "Props'.any",
                "pub mod Base\npub mod Own\npub mod Mon\npub mod Props\npub mod Block\npub mod Private\npub mod Again\npub mod Round\npub mod Twin\npub mod Face\npub mod Zero\npub mod Note\npub mod Two\n"
                "read" => m.term(&mut names, &mut g, at, &scope)?,
                (ty, g.global_at(built, at_the_first_plus(0), at))
                ))],
                ))],
                ..BuiltModule::default()
                ..BuiltModule::default()
                ..BuiltModule::default()
                ..BuiltModule::default()
                ..BuiltModule::default()
                ..BuiltModule::default()
                ..BuiltModule::default()
                ..BuiltModule::default()
                ..BuiltModule::default()
                ..BuiltModule::default()
                ..BuiltModule::default()
                ..CheckOptions::on(stack)
                ..CheckOptions::on(stack)
                ..GuestScope::default()
                ..GuestScope::default()
                .0
                .into(),
                .into(),
                .into(),
                .iter()
                .iter()
                .map(super::stated_use)
                .map(super::stated_use)
                .map(|(path, passes)| UseLine {
                .map(|(path, rename, names, up)| UseLine {
                .map(|d| d.status == Status::Admitted),
                .map(|it| format!("{}.{}", it.holder, it.spelling));
                .map(|text| Stretch::at_the_margin(text, crate::span::Handle(0)))
                .split(' '),
                ]
                ]
                ]
                ]),
                _ => format!("lib.{module} {given}"),
                _ => {
                c.prints.into_iter().map(|it| it.1.text).collect::<String>(),
                cache: dir.map(|dir| crate::session::Cache { dir, threads: 0 }),
                cache: Some(crate::session::Cache { dir, threads: 0 }),
                false => g.placeholder(at),
                g.clause(Lhs::Alias, body, Vec::new(), at);
                k - 1
                keeps_records: if packs { |_, _| true } else { |_, _| false },
                let body = m.term(&mut names, &mut g, m.stretch(k + 1), &scope)?;
                let built = m.named("H.Goals", &nm("built"))[0].global;
                let f = names.given(&nm(name), "the host", at)?;
                let mut g = builder.group(&[level], &[&block]);
                let ty = g.universe(Level::num(0), at);
                let ty = m.term(&mut names, &mut g, m.stretch(k), &scope)?;
                m.submit(&names, &g.function(f, ty).expect("closes"));
                m.term(&mut names, &mut g, at, &scope)?,
                m.term(&mut names, &mut g, m.stretch(1), &scope)?,
                reads: super::leaves(&[
                reads: super::leaves(&["L.Again.{W}"]),
                reads: super::leaves(&["L.Own.{Holds, at, emp, ◌∗◌}", "L.Block.{x}"]),
                reads: super::leaves(&[AROUND, &["L.Note.{ε}"]].concat()),
                reads: super::leaves(&[PROVES[0], PROVES[1], "H.Goals.{built}"]),
                reads: super::leaves(&TWINS),
                reads: Vec::from_iter(super::leaves(&["L.Note.{ε}"]).into_iter().map(|leaf| {
                root.decls.clone(),
                stretches: (UNDER_A_LET.iter().flat_map(|it| [it.1, it.2]))
                stretches: [
                stretches: ["count ≡ zero", "simp counts"]
                stretches: ["ε · ε ≡ ε", "let p : ε · ε ≡ ε = ? in ε ≡ ε"]
                stretches: vec![Stretch::at_the_margin("W", crate::span::Handle(0))],
                stretches: vec![Stretch::at_the_margin(READ, crate::span::Handle(0))],
                true => g.local(monoid, at),
                uses,
                uses: [
                uses: [
                uses: vec![super::stated_use(UseLine {
                uses: vec![super::stated_use(UseLine {
                uses: vec![super::stated_use(UseLine::new(
                uses: vec![super::stated_use(UseLine::new(
                uses: Vec::from_iter(super::leaves(&TWINS).into_iter().map(applied)),
                }
                })
                })
                })),
                })],
                })],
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
            "(Holds : Type 0) → Holds → lib.Own.Holds {a}",
            "(Holds : Type 0) → Holds → lib.Own.Holds {a}",
            "(lib.Laws.none {a}, lib.Laws.is {a, _})",
            "a module is applied as in",
            "abbrev m : Mon ℕ\nm = nat\n\nuse lib.Props m as M\n\npub p : M.W → ℕ\np w = ε",
            "all",
            "already names module",
            "before" => (g.universe(Level::num(1), at), g.universe(Level::num(0), at)),
            "before" => builder.group(&[], &[]),
            "e : count ≡ N.count\ne = refl\n",
            "e : ε ≡ D.ε\ne = refl\n",
            "e : ℕ\ne = ε nat\n",
            "from L.Own {w} use count",
            "from lib.Base use Some\nmod Inst ⦃c : Some⦄ (A : Type 0) where\n\npub T : Type 0\nT = A\n",
            "from lib.Base use zero, Some\n\ninstance pub sole : Some\nsole = record { n = zero }\n",
            "from lib.Base use zero, ◌≡◌\n{lines}\ng : t ≡ t\ng = ?g\n"
            "from lib.Base use zero\nfrom lib.First zero zero use\n",
            "from lib.Base use zero\npub from lib.First zero zero use first\n",
            "from lib.Base use zero\npub use lib.First zero zero as F\n",
            "from lib.Base use ℕ, suc\nmod In\nmod Hid {k} (j : ℕ) where\npub from In {k + 1} (suc j) use L, [], ◌∷◌, len, f, K, k, Law\n",
            "from lib.Base use ℕ, zero, suc, ◌≡◌\nmod In {l} (j : ℕ) where\n\ninfixr 5 ◌∷◌\npub data L : Type l where\n  [] : L\n  ◌∷◌ : ℕ → L → L\n\nabbrev pub len : L → ℕ\nlen [] = j\nlen (_ ∷ xs) = suc (len xs)\n\npub f : L → L\nf xs = xs\n\nabbrev pub K : ℕ → ℕ → ℕ\nK x y = x\n\npub k : ℕ\nk = j\n\nabbrev pub Law : Type 0\nLaw = K zero k ≡ zero\n",
            "from lib.Base use ℕ, zero\n\npub one : ℕ\none = zero\n",
            "from lib.Base use ℕ, zero\nfrom lib.Shut zero use U\n\n{text}"
            "from lib.Base use ℕ, zero\nmod Over {k} where\nuse lib.Veil {k} as V\n\npub t : V.T\nt = V.T.mk\n\npub asks : (V.T → V.T.Below (λ _. ℕ) V.T.mk → V.Up → V.Zero → ℕ) → ℕ\nasks _ = zero\n",
            "from lib.Base use ℕ, zero\nmod Unf {k} where\n\nunfoldable pub e : ℕ\ne = zero\n",
            "from lib.Base use ℕ, ◌≡◌, refl, Some\nmod Classed (k : ℕ) ⦃c : Some⦄ where\n\npub get : ℕ\nget = c.n\n\npub got : get ≡ c.n\nunfolding get\ngot = refl\n\npub ruleset classed = got\n",
            "from lib.Base use ℕ, ◌≡◌\nmod Given (f : ℕ → ℕ) (law : (n : ℕ) → f n ≡ n) where\n\npub once : {n : ℕ} → f n ≡ n\nonce {n = n} = law n\n\npub ruleset given = once\n",
            "from lib.Base use ℕ\nfrom lib.F{depth} ℕ ℕ use T, N.T\n\nf : T → T\nf x = x\n"
            "from lib.Base use ℕ\nfrom lib.Mon use Mon, other\nmod Two (G : Mon ℕ) where\npub use lib.Props G as P\npub use lib.Props (other G) as Q\n",
            "from lib.Base use ℕ\nmod Both (j : ℕ) where\npub from lib.First j j use first\npub use lib.First j j as Q\n",
            "from lib.Base use ℕ\nmod False (j : ℕ) where\n\nabbrev pub ⊥ : Type 0\n⊥ = ℕ\n",
            "from lib.Base use ℕ\nmod First (a b : ℕ) where\n\nabbrev pub first : ℕ\nfirst = a\n",
            "from lib.Base use ℕ\nmod In (j : ℕ) where\n\npub data T : Type 0 where\n  mk : T\n\nabbrev pub t : T\nt = mk\n\npub data U : Type 0 where\n  up : ℕ → U\n\nunfoldable pub v : ℕ\nv = j\n",
            "from lib.Base use ℕ\nmod In\nmod Shut (j : ℕ) where\npub from In j use T, t, U\nunfoldable pub from In j use v\n",
            "from lib.Base use ℕ\nmod Swap (x y : ℕ) where\npub from lib.First y x use first as submodule\n",
            "from lib.Base use ℕ\nmod Twice (p q : ℕ) (i : 𝕀) where\npub from lib.Swap p q use submodule\n",
            "from lib.Base use ℕ\npub use lib.Base as N\nmod Over (j : ℕ) where\npub from lib.First j j use first\n\npub f : ℕ\nf = j\n\npub data D : Type 0 where\n  d : D\n",
            "from lib.Dots use ε\nfrom lib.Props use ε\n",
            "from lib.Face.Up .. use holds\n",
            "from lib.Face.Up {0} use holds\n",
            "from lib.False zero use ⊥ as Prim\n\nt : package.Prim.⊥ → Prim\nt = absurd\n",
            "from lib.Hid {0} m use K",
            "from lib.Hid {0} m use ◌∷◌\n    infixl 5 ◌∷◌",
            "from lib.Hid {0} n use f as h",
            "from lib.Hid {0} zero use len, L\nfrom lib.Shut zero use v\n\nx : ℕ\nx = len L.[]\n\ny : zero ≡ zero\nunfolding v\ny = refl\n",
            "from lib.Mon use Mon, nat\nmod Lift {k} where\npub from lib.Props nat use R, ◌·◌ as ◌⋆◌\n",
            "from lib.Mon use nat\npub use lib.Zero as Z\npub use lib.Props nat as N\n",
            "from lib.NoteDots nat use count\nuse lib.NoteDots as N\n",
            "from lib.Odd zero use lib as l, Prim as p\n\nn : ℕ × ℕ\nn = (l, p)\n",
            "from lib.Own .. use Holds\n\nx : Holds\n",
            "from lib.Own .. use holds\nfrom lib.Levels .. use T\n",
            "from lib.Own .. use holds\nfrom lib.Levels {0, ℓ + 1} use T\n",
            "from lib.Own .. use holds\nfrom lib.Props lib.Mon.nat use ε\n",
            "from lib.Own {0} use holds\nfrom lib.Own {1} use holds\n",
            "from lib.Own.Box {0} use it\n",
            "from lib.Props .. use ε\nfrom lib.Note .. use laws\n",
            "from lib.Props nat use W, w\n\nmod _ where\n  from lib.Own {0} use Fml, emp as w\n\n  f : W → Fml\n  f (w n) = w",
            "from lib.Props {a} G use ◌·◌, ε, W, w, R, twice, laws\nuse lib.Props (other G) as O\nuse lib.Note nat as N\n\np : (x : X) → ε · (ε · x) ≡ x\np x = simp laws\n\nq : (x : X) → O.◌·◌ O.ε x ≡ x\nq = O.ε-left\n\nf : R → W\nf r = w (R.it r)\n\nn : (x y : W) → Id W x y → Type a\nn = W.NoConfusion {0} X\n\ns : X → X\ns = ε ·◌\n\nt : X → X\nt x = twice {0} zero x\n\nu : N.P.ε ≡ lib.Props.ε nat\nu = refl\n",
            "from lib.Zero use first\nuse lib.Lift {a} as L\n\np : first ≡ zero\np = refl\n\nq : L.R → ℕ\nq r = L.◌⋆◌ (L.R.it r) zero\n",
            "from package.lib.Base use ℕ\nmod Odd (j : ℕ) where\n\npub lib : ℕ\nlib = j\n\npub Prim : ℕ\nPrim = j\n",
            "glued: \"n ≡ n\"",
            "goal' = goal.built",
            "h : F.Up.Holds\nh = lib.Own.holds {(ℓ + 1) ⊔ 3}\n",
            "h xs ≡ xs",
            "H.Answer" | "H.Block" | "H.Below" | "H.Other" => BuiltModule {
            "H.Cites" => BuiltModule {
            "H.Dots" | "H.More" | "H.Named" => BuiltModule {
            "H.Empty" => BuiltModule::default(),
            "H.Face" | "H.Same" => BuiltModule {
            "H.Goals H.Face H.Over H.Hole H.Let H.Cites H.Answer H.Block H.Below H.Empty H.Same H.Lacks H.Other H.Twin H.Dots H.More H.Named H.Nor H.Two"
            "H.Goals" => BuiltModule {
            "H.Lacks" => BuiltModule {
            "H.Let" => BuiltModule {
            "H.Nor" => BuiltModule {
            "H.Over" | "H.Hole" => BuiltModule {
            "H.Twin" => BuiltModule {
            "H.Two" => BuiltModule {
            "has its arguments already",
            "has its arguments already",
            "has its arguments already",
            "has its arguments already",
            "has its own",
            "has its own",
            "Holds {b} → Holds {a} | from lib.Own use Holds",
            "Holds → lib.Own.Holds {a} → Holds | from lib.Own {a + 1} use Holds",
            "ImplicitRequired",
            "in place of `..`",
            "in place of `..`",
            "in place of `..`",
            "in place of `..`",
            "in place of `..`",
            "instance i : lib.Base.Some\ni = record { n = ε }\n\nfrom lib.Inst x use T",
            "instance i : lib.Base.Some\ni = record { n = ε }\n\nfrom lib.Inst ⦃c = i⦄ x use T",
            "it count ≡ zero",
            "len (n ∷ (n ∷ xs)) ≡ n",
            "len (n ∷ xs) ≡ len (f xs)",
            "len (◌∷◌ n (◌∷◌ n xs)) ≡ n",
            "lib.App.Over",
            "lib.At",
            "lib.Bind",
            "lib.Both",
            "lib.Boxed",
            "lib.Classed",
            "lib.Dots",
            "lib.DotsTwice",
            "lib.False",
            "lib.Far0",
            "lib.First",
            "lib.Given",
            "lib.Hid",
            "lib.Hid.In",
            "lib.Inst",
            "lib.Laws",
            "lib.Levels",
            "lib.Lift",
            "lib.NoteDots",
            "lib.Odd",
            "lib.OnAx",
            "lib.One",
            "lib.Over",
            "lib.Own.Holds {a + 1} → lib.Own.Holds {a} → lib.Own.Holds {a + 1}",
            "lib.Own.Holds {b} → lib.Own.Holds {a}",
            "lib.Past",
            "lib.Plain",
            "lib.Rows",
            "lib.Shut",
            "lib.Shut.In",
            "lib.Sole",
            "lib.Swap",
            "lib.Twice",
            "lib.Two",
            "lib.Unf",
            "lib.UnfF",
            "lib.Veil",
            "lib.Veil.In",
            "lib.Zero",
            "m : Mon ℕ\nm = nat\n\nuse lib.Props m as M\n\npub p : M.W → ℕ\np w = ε",
            "m : Mon ℕ\nm = nat\n\nuse lib.Props m as M\n\npub ruleset r = M.ε-left",
            "mod _ (H : Mon ℕ) where\n  from lib.Note H use ◌⋆◌\n\n  mod _ (p : (zero ⋆ zero) ≡ zero) where\n    y : ℕ\n    y = zero ⋆ zero\n\nmod _ (K : Mon ℕ) where\n  from lib.Note K use ◌⋆◌\n  from lib.Props K use ε\n  use lib.Props G as Q\n\n  z : ℕ\n  z = zero ⋆ (Q.any).n\n",
            "mod _ (S : Type 0) (lib : S → S) where\n  from package.lib.Bind S use ◌>>=◌\n\n  both : S → S × S\n  both = do\n    x ← lib\n    y ← lib\n    λ s. (x, y)\n",
            "mod _ {a} where\n  from lib.Own .. use Holds\n",
            "mod App {a} where\nfrom lib.Own .. use holds\n",
            "mod App {a} where\nmod App {b} where\n",
            "mod At {k} (A : Type k) where\n\npub it : Type k\nit = A\n",
            "mod Bind (S : Type 0) where\n\ninfixl 1 ◌>>=◌\npub ◌>>=◌ : {A B : Type 0} → (S → A) → (A → S → B) → S → B\n◌>>=◌ m k s = k (m s) s\n",
            "mod Boxed {k} where\npub use lib.At (Type k) as A\n",
            "mod In {l} where\n\npub data T : Type l where\n  mk : T\n\npub data S : Type l where\n  s : S\n",
            "mod In\nmod Veil {k} where\npub from In {k + 1} use T\npub from In {k + 2} use S as Up\npub from In {0} use S as Zero\n",
            "mod Kid\nuse Kid {0} as K\nfrom K use *\n",
            "mod Laws {k} where\nfrom lib.Base use ℕ, zero, ◌≡◌, refl\nfrom lib.Own {0} use count, count-zero\n\npub none : count ≡ zero\nnone = count-zero\n\npub it {j} : {A : Type j} → A → A\nit x = x\n\npub is {j} : {A : Type j} (x : A) → it x ≡ x\nunfolding it\nis x = refl\n\npub ruleset back = (← none)\n\npub ruleset all = (none, is)\n",
            "mod Levels {a b} where\npub from lib.Own {b} use holds\n\nabbrev pub T : Type ((a ⊔ b) + 1)\nT = Type (a ⊔ b)\n",
            "mod Past (i : 𝕀) where\npub from lib.Zero use first\n",
            "mod Rows {k} where\npub use lib.Boxed {k + 1} as Up\n",
            "mod UnfF {k} where\npub from lib.Unf {k} use e\n",
            "n : (x y : W) → Id W x y → Type a\nn = W.NoConfusion {0} X\n",
            "names something else",
            "NoProofFound",
            "NoProofFound",
            "NoSuchName",
            "one line for its parameters",
            "p : (x : X) → O.◌·◌ O.ε x ≡ x\np x = search (laws, O.laws)\n",
            "p : (x : X) → O.◌·◌ O.ε x ≡ x\np x = search laws\n",
            "p : B.count ≡ zero\np = rw count-zero refl\n",
            "p : B.count ≡ zero\np = search (count-zero, B.count-zero)\n",
            "p : B.count ≡ zero\np = search count-zero\n",
            "p : B.count ≡ zero\np = simp counts\n",
            "p : lib.Props.◌·◌ (other nat) N.ε zero ≡ zero\np = simp N.laws\n",
            "Path L (h xs) xs",
            "Path ℕ (suc (len xs)) (len (f xs))",
            "proof" => (
            "pub from lib.Dots .. use ε\npub from lib.Props .. use ε-left\npub use lib.Dots .. as D\n",
            "pub from lib.First lib.Ax.ax lib.Ax.ax use first\npub use lib.First lib.Ax.ax lib.Ax.ax as F\n",
            "pub from lib.First lib.Ax.ax lib.Ax.ax use nope\n",
            "pub from lib.Note .. use ε, ◌⋆◌, laws\npub use lib.Note .. as It\npub use It.P\npub from lib.Own {0} use count\n",
            "pub from lib.Props .. use ◌·◌, ε, ε-left, W, w, R, twice, any, laws\n",
            "record P {A : Type a} (p : A) : Type 0 where\n\nmod _ (x : X) (p : P {A = ε · x ≡ x} (simp laws)) where\n  y : X\n  y = x\n",
            "RewriteNoOccurrence",
            "RewriteNoOccurrence",
            "Scope ConstructorOfWrongType",
            "Scope",
            "Scope",
            "these arguments reach no name",
            "these arguments reach no name",
            "three",
            "u : Unit {0}\nu = tt\n\nuse (lib.Own {0}).{emp, No.{}}\n",
            "use (lib.Own {0} ..).{holds}\n",
            "use H.Goals {w} as goal",
            "use lib.Dots nat as D\nfrom lib.DotsTwice nat use D.ε\n",
            "use lib.Face {0} as F\nfrom F.Up {0} use holds\n",
            "use lib.False zero as Prim\n\nt : package.Prim.⊥\nt = zero\n",
            "use lib.Lift {a} as R\nuse lib.Face {a} as F\n\ny : ℕ\ny = (F.Up.some).n\n\nz : ℕ → ℕ\nz F = F\n",
            "use lib.Own {0} as O\nfrom O {1} use holds\n",
            "use lib.Own {0} as O\nuse lib.Own {1} as O\n",
            "use lib.Rows {a} as R\n\ny : Type (a + 2)\ny = R.Up.A.it\n",
            "use lib.Two nat as T\nuse lib.Shut zero as S\nuse lib.Far0\n\nx : ℕ × ℕ × ℕ\nx = (T.P.ε, T.Q.ε, Far0.F.first)\n\ny : S.v ≡ zero\nunfolding S.v\ny = refl\n",
            "use lib.Unf {a} as U\nfrom lib.UnfF {a} use e\n\nc : e ≡ zero\nunfolding lib.Unf.e\nc = refl\n",
            "x : ℕ × ℕ\nx = (lib.Plain.Z.first, (lib.Plain.N.any).n)\n",
            "x : ℕ\nx = lib.Via.P.one\n",
            "zero ≡ lib.Own.count {3}",
            "{decls:?}"
            "{header}\ng : (x : ℕ) → x ≡ zero\ng x = rw {set}\n"
            "{HEAD}  mod _ (m : ℕ) where\n    {lines}\n\n    g : (xs : L) → {stated}\n    g xs = ?\n"
            "{line} {level}"
            "{nat}use lib.Props {argument} as P\n\ne : ℕ\ne = twice P.ε P.ε\n"
            "{row}: {is:?}"
            "{set}mod _ {{c d}} where\n  p : lib.Own.count {{{level}}} ≡ zero\n  p = simp r\n"
            "{y : ℕ} → K n y ≡ n",
            "← lib.Own.count-zero {3}",
            && print.contains("\nfrom L.Own {ℓ} use ◌∗◌\n"),
            && print.contains("\nmod Goals {ℓ} where\n")
            &*shown.glued,
            &[
            &[
            &["c : e ≡ zero\nunfolding lib.Unf.e\n"],
            &["from lib.Odd zero use Prim as Prim', lib as lib'"],
            &["from lib.Plain.Z use first", "(lib.Plain.N.any).n"],
            &["from lib.Rows {a} use Up.A.it"],
            &["from package.lib.Bind S use ◌>>=◌", "both = do x ← lib;"],
            &["p : first ≡ zero", "q r = ◌⋆◌ (L.R.it r) zero"],
            &["use lib.Via\n", "x = Via.P.one"],
            &["use P.ε, Q.ε as ε'\n", "unfolding v\n"],
            &["x = len Hid.[]", "unfolding Shut'.v"],
            &["y = (F.Up.some).n"],
            (
            (
            (
            (
            (
            ("A", text.to_string()),
            ("Base", BASE),
            ("L.Again", "pub from L.Private use W\n".to_string()),
            ("L.Base", in_l(BASE)),
            ("L.Face", in_l(FACE)),
            ("L.Mon", in_l(MON)),
            ("L.Note", in_l(NOTE)),
            ("L.Own", in_l(OWN)),
            ("L.Private", "use L.Props L.Mon.nat as N\npub from N use W\n".to_string()),
            ("L.Props", in_l(PROPS)),
            ("L.Round", "mod Round {k} where\npub use H.Goals {k}\n".to_string()),
            ("L.Zero", "pub from L.Own {0} use count-zero\n".to_string()),
            ("Mon", MON),
            ("Note", NOTE),
            ("Props", &*props),
            (c.stopped.is_some(), kinds)
            )
            ),
            ),
            ),
            ),
            ),
            ),
            ..CheckOptions::on(stack)
            ..GuestScope::default()
            ..GuestScope::default()
            ..it
            .chain([line, ": count ≡ ", "proof = simp counts"])
            .decls
            .flat_map(|d| &d.errors)
            .into_iter()
            .iter()
            .map(|e| e.kind.name());
            // (by the headers alone, a line that states a level is no way to its item)
            0 => "mod F0 (A B : Type 0) where\n\npub T : Type 0\nT = A\n".to_string(),
            ],
            ][..],
            _ = m.builder().module_line(&[level("a")?, level("b")?]);
            _ = m.builder().module_line(&[level]);
            _ => builder.group(&[level], &[&block]),
            _ => format!(
            _ => None,
            _ => return Err("a node".into()),
            _ => {
            admitted.contains(row),
            applied,
            applied: applied.clone(),
            assert!(print.contains(part), "{part} in {print}");
            assert!(print.contains(part), "{part} in {print}");
            assert_eq!((&*f.name, f.status), ("f", Status::Admitted));
            assert_eq!(refusal(HEAD, &back), "", "{back}");
            assert_eq!(root.stopped.is_some(), refused, "{root:?}");
            assert_eq!(ways, ["H.Dots.laws", "H.Dots.ε"]);
            body,
            check_with(&text, "lib.App", &mut MemoryModules(texts.collect()), opts)
            checked(text, "A")
            crate::message::Part::Import(line) => Some(crate::names::use_line(line)),
            decls.iter().all(|d| d.status == Status::Admitted),
            f.steps.elaboration
            false => "(let m = nat in m)",
            false,
            for (k, name) in [(0, "goal"), (2, "proof"), (4, "up"), (6, "low")] {
            g.clause(Lhs::Alias, body, Vec::new(), at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            goal.computed.as_deref(),
            is == (false, vec![]),
            is,
            let (at, uses) = (m.stretch(0), super::leaves(&["L.Again.{W}"]));
            let (opts, hosts) = (CheckOptions::on(stack), ["H".to_string()]);
            let (ty, body) = (g.universe(Level::num(1), at), g.universe(Level::num(0), at));
            let at = Span::default();
            let back = format!("  g : (xs : L) → {stated} → {form}\n  g xs p = p\n");
            let body = m.term(&mut names, &mut g, at, &scope)?;
            let body = match goal {
            let c = check_with(&entry, "lib.App", &mut resolve, CheckOptions::on(stack));
            let c = crate::session::check_modules(&roots, &mut resolve, opts).expect("opens");
            let c = print_modules(&roots, &mut resolve, CheckOptions::on(stack)).expect("opens");
            let c = run(&format!("{HEAD}from {path} use {names}\n\n{text}\n"));
            let decls = &c.module("H.Let").expect("the root").decls;
            let f = c.decls.last().expect("f");
            let f = names.given(&nm("cites"), "the host", at)?;
            let f = names.given(&nm("more"), "the host", at)?;
            let f = names.given(&nm(goal), "the host", at)?;
            let given = match k + 2 < UNDER_A_LET.len() {
            let kind = |d: &crate::session::DeclReport| Some(d.errors.first()?.kind.name());
            let kinds = Vec::from_iter(c.decls.iter().filter_map(kind));
            let level = names.given(&nm("ℓ"), "the host", Span::default())?;
            let mut g = builder.group(&[level], &[&block]);
            let mut g = m.builder().group(&[], &[]);
            let mut g = m.builder().group(&[], &[]);
            let mut level = |it| names.given(&nm(it), "the host", Span::default());
            let mut resolve = MemoryModules(map);
            let mut resolve = WithPlugins::new(Box::new(texts), plugins).expect("roots");
            let mut resolve = WithPlugins::new(texts, plugins).expect("roots");
            let opts = CheckOptions {
            let opts = CheckOptions {
            let path = match given {
            let plugins = Plugins::new(vec![Arc::new(Host)]).expect("one");
            let plugins = Plugins::new(vec![Arc::new(Host)]).expect("one");
            let refused = ["H.Lacks", "H.Named", "H.Nor"].contains(&&*root.name);
            let root = c.checked.module(root).expect("the root");
            let roots = ["H.Let".to_string()];
            let roots = [root.to_string()];
            let scope = GuestScope {
            let scope = GuestScope {
            let texts = Box::new(MemoryModules(Map::from_iter(all)));
            let texts = MemoryModules(Map::from_iter(files.map(|(n, t)| (n.to_string(), t))));
            let texts = modules().into_iter();
            let texts = texts.map(|(name, text)| (name.to_string(), text.to_string()));
            let ty = g.universe(Level::num(0), at);
            let ty = g.universe(Level::num(0), at);
            let ways = crate::session::passed_on_below("H", &hosts, &mut resolve, &opts);
            let ways = Vec::from_iter(ways.filter(|it| !["H.M", "H.N"].contains(&&it[..3])));
            let ways = ways
            m.submit(&names, &g.function(f, ty).expect("closes"));
            m.submit(&names, &g.function(f, ty).expect("closes"));
            m.submit(&names, &g.function(f, ty).expect("closes"));
            name,
            panic!("{row}");
            pat,
            record_info,
            refusal(&format!("{base}{line}\n"), &text),
            return an_answer(m, names, name == "H.Block");
            return Ok(());
            return Ok(());
            return over_a_monoid(m, names, nth);
            return under_a_let(m, names);
            root += &format!("pub mod {name}\n");
            shown.normal.as_deref(),
            Some("suc (len xs) ≡ len (f xs)"),
            true => "coe 0 0 (i. Mon ℕ) let m = nat in m",
            true,
            ty: ty_,
            uses: leaves.into_iter().map(applied).collect(),
            uses: super::leaves(AROUND),
            value = g.app(value, Argument::Explicit(given), at);
            value,
            Vec::from_iter(decls.iter().map(|d| d.status == Status::Admitted))
            }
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
            };
            };
            };
            };
            };
            };
            };
        ""
        ""
        "#\nfrom lib.Props nat use ε\nmod App (x : W nat) where\n",
        "(G : Mon ℕ) → (n : ℕ) → P.◌·◌ G (P.ε G) n ≡ n",
        "(G : Mon ℕ) → (x : ℕ) → P.◌·◌ (other G) (P.ε (other G)) x ≡ x",
        "(G : Mon ℕ) → P.R G → ℕ × P.R G",
        "(G : Mon ℕ) → P.W G",
        "(G : Mon ℕ) → {x : ℕ} → P.◌·◌ G (P.ε G) x ≡ x",
        "\n-- over a monoid\nmod Over (G : Mon.Mon Base.ℕ) where\nfrom L.Props G use ε, ◌·◌\n";
        "\nfrom L.Face {ℓ} use count, counts\n",
        "\nfrom L.Face {ℓ} use Up.count-zero\n",
        "\nfrom L.Zero use count-zero as count-zero'\n",
        "\ngoal = Twin.T.Below {ℓ, _} (λ _. Twin.T {ℓ}) Twin.T.c\n",
        "\nmod _ (M : Mon ℕ) where\n  from lib.Props M use ε\n  #\n  e : ℕ\n  e = twice ε ε\n",
        "\nproof = simp counts\n",
        "\nread = Own.at {ℓ, _} (Own.at {ℓ, 0} (Own.Holds {ℓ}) Own.emp) (Own.emp ∗ Own.emp)\n";
        "a host of levels".into()
        "Brings|Note|nat|P.ε|e : ε ≡ lib.Props.ε nat\ne = refl",
        "Brings|Note||P.ε|",
        "DotsTwice.D|Props|nat|ε|e : ℕ\ne = ε",
        "DotsTwice|Props|nat|ε, ε-left|p : lib.Props.◌·◌ nat ε zero ≡ zero\np = ε-left zero",
        "DotsTwice|Props||ε|e : ℕ\ne = ε nat",
        "Dots|Props|nat nat|ε|",
        "Dots|Props|nat|any|k : ⦃c : Some⦄ → ℕ\nk ⦃c⦄ = c.n\n\nn : ℕ\nn = k",
        "Dots|Props|nat|ε, ◌·◌, ε-left, laws, W, w, R|p : (x : ℕ) → ε · x ≡ x\np = ε-left\n\nq : ε · (ε · zero) ≡ zero\nq = simp laws\n\nf : R → W\nf r = w (R.it r)\n\ne : ε ≡ lib.Props.ε nat\ne = refl",
        "Dots|Props|zero|ε|",
        "Dots|Props|{0, 0}|ε|",
        "Dots|Props|{0}|ε|e : ℕ\ne = ε nat",
        "Dots|Props|{1}|ε|e : ℕ\ne = ε nat",
        "Dots|Props||ε, twice|e : ℕ\ne = twice {0, 0} nat zero (ε nat)",
        "elim [ ℕ.zero ↦ ε | ℕ.suc k ↦ k · ε ]",
        "from H.Two {0, 1} use T\nuse H.Two\n\nt : T\nt = Type 0\n\nu : Two.T {1, 0}\nu = Type 0\n";
        "from lib.Base use zero, suc, ◌≡◌, refl\nfrom lib.Twice zero (suc zero) 0 use submodule\n";
        "from lib.Base use ℕ, zero, ◌≡◌, refl, Some\nfrom lib.Mon use Mon, nat, other\n";
        "from lib.Base use ℕ\nfrom lib.Mon use nat\nfrom N use ε\nuse lib.Props nat as N\n";
        "from lib.Base use ℕ\nfrom lib.Over use asks, t\n\ng {b} : ℕ\ng = asks {b} ?\n\nh : ℕ\nh = elim (t {0}) [ ]\n",
        "from lib.Props (let m = nat in m) use twice`",
        "from lib.Props nat use ε\n#\ne : ℕ\ne = twice ε ε\n",
        "from lib.Props nat use ε\n#\ne : ℕ\ne = ε · ε\n",
        "from lib.Props use W\n#\nmod _ (M : Mon ℕ) where\n  from lib.Props M use twice\n\n  e : ℕ → ℕ\n  e x = twice x x\n\nf : ℕ\nf = ε nat\n",
        "from lib.Props use ε\nuse lib.Props nat as P\n#\ne : ℕ\ne = twice nat P.ε (ε nat)\n",
        "from lib.Props … use twice`, with the module's arguments",
        "H"
        "ImplicitRequired"
        "k : ⦃c : Some⦄ → ℕ\nk ⦃c⦄ = c.n\n\nfrom lib.Own {1} use count as some\n\nn : ℕ\nn = k\n";
        "L.Note.{ε-left}",
        "L.Props.{R, ε}",
        "L.Props.{ε, W, w, twice}",
        "L.Props.{ε, ε-left}",
        "L.Props.{ε, ◌·◌, ε-left}",
        "L.Props.{ε, ◌·◌}",
        "L.Props.{ε-left}",
        "L.Props.{ε-left}",
        "let a : W = w (twice ε ε) in a",
        "LevelsDots|Levels|{0, 0}|T|t : T\nt = Type 0",
        "LevelsDots|Levels|{0, 1}|holds|h : lib.Own.Holds {1}\nh = holds",
        "LevelsDots|Levels|{0, 1}|T|t : T\nt = Type 0",
        "LevelsDots|Levels|{0}|T|",
        "LevelsDots|Levels|{1, 0}|holds|h : lib.Own.Holds {1}\nh = holds",
        "LevelsDots|Levels||holds|",
        "LevelsDots|Levels||T|t : T {1, 0}\nt = Type 0",
        "mod App {a} where\nfrom lib.Own {a} use holds\n#\nabbrev T : Type 0\nT = Holds\n",
        "mod Face {ℓ} where\npub from L.Own {ℓ + 1} use holds\n"
        "Mon ℕ → (x : ℕ) → P.◌·◌ nat (P.ε nat) x ≡ x",
        "Mon ℕ → ℕ → ℕ",
        "NoteDots.It|Note|nat|ε-left|p : ℕ → ℕ\np x = ε-left x 0",
        "NoteDots|Note|nat|ε, P.ε as ε'|no : ε ≡ ε'\nno = refl",
        "NoteDots|Note|nat|ε, ◌⋆◌, laws, P.ε as ε'|p : (ε ⋆ ε ⋆ ε') ≡ lib.Props.ε nat\np = simp laws\n\nq : ε ≡ lib.Props.ε (other nat)\nq = refl",
        "NoteDots|Note|{0}|P.ε|",
        "NoteDots|Note||ε|",
        "pub from L.Note .. use ε\npub use Note.P\npub from L.Note .. use laws\n-- the `use` lines below are this print's own: the module states none of them\nuse L.Note ..\n"
        "use lib.Own {1} as O\nfrom O use holds\n#\nabbrev T : Type 0\nT = Holds\n",
        "use lib.Props nat as P\n#\ne : ℕ\ne = twice P.ε P.ε\n",
        "use lib.Props nat as P\nfrom P use ε\n#\ne : ℕ\ne = twice ε ε\n",
        "{header}\ng : lib.Own.Holds {{a}} → lib.Own.Holds {{0}}\ng x = x\n"
        "{header}\n{block}  g : (x : ℕ) → lib.Props.◌·◌ G ε x ≡ lib.Props.◌·◌ nat x x\n  g x = ?\n"
        "{HEAD}  use lib.Hid {{0}} zero as Z\n\n  g : (xs : Z.L) (Z : ℕ) → ℕ\n  g xs Z = ?\n"
        "{HEAD}from lib.Few use ε\nfrom lib.Dots nat use W\n\nx : W → ℕ\nx _ = ε nat\n"
        "{print}"
        "{print}"
        "{said}"
        "{said}"
        "{TERMS}\np : (x : X) → O.◌·◌ O.ε x ≡ x\np = O.ε-left\n\nq : (x : X) → ε · (ε · x) ≡ x\nq x = simp laws\n\nk : ⦃c : Some⦄ → ℕ\nk ⦃c⦄ = c.n\n\nn : ℕ\nn = k\n"
        "ε-left",
        "ε-left",
        "λ G. let p : ε · G ≡ G = ε-left G in p",
        "λ n. elim n [ ℕ.zero ↦ rw ε-left | m ↦ search ε-left ]",
        "λ r. (R.it r, record { it = ε })",
        "λ {x}. ε-left x",
        &self,
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("  p : (ε ⋆ ε ∘ ε) ≡ (ε ⋆ (ε ∘ ε))\n  p = refl\n", ""),
        ("  p : ε ≡ lib.Props.ε (other H)\n  p = refl\n", ""),
        ("at B.Holds (emp ∗ emp)", "at B.Holds (emp ∗ emp)"),
        ("B.at ℕ (B.◌∗◌ B.emp B.emp)", "B.at ℕ (B.◌∗◌ emp emp)"),
        ("f (n ∷ xs) ≡ xs", None, "Path L (f (n ∷ xs)) xs"),
        ("f : B.Box → B.Fml\nf = B.Box.it\n", ""),
        ("f : B.Box → B.Fml\nf = Box.it\n", MISMATCH),
        ("f : B.Fml → B.Fml\nf x = x ∗ x\n", MISMATCH),
        ("f : Box → Fml\nf = Box.it\n", ""),
        ("f : Fml → Fml\nf x = x ∗ emp\n", ""),
        ("f : R → W\nf r = w (R.it r)\n", ""),
        ("from B use\nuse lib.Base as B\n", true),
        ("from lib.Base use\n", true),
        ("from lib.Base use\nmod App (lib : Nope) where\n", false),
        ("from lib.Base use\nmod App (lib : Type 0) where\n", true),
        ("from lib.Base {0} use zero\n", "has no level parameters"),
        ("from lib.Base {0} use\n", false),
        ("from lib.Base ℕ use zero", "Scope"),
        ("from lib.Face use HoldsUp\n", "is not given them all"),
        ("from lib.First tt tt use\n", false),
        ("from lib.Gone ℕ use ε", "Scope"),
        ("from lib.Hid {0} m use K, k", "K n k ≡ n", "K n k ≡ n"),
        ("from lib.Hid {0} m use K, Law", "Law", "Path ℕ 0 0"),
        ("from lib.Nope use\nmod App {a} where\n", false),
        ("from lib.Own {0, 0} use holds\n", "takes 1 level(s)"),
        ("from lib.Own {16777216 + 1} use holds\n", "larger than"),
        ("from lib.Own {_ + 1} use holds\n", "takes no `_`"),
        ("from lib.Own {ℓ} use holds\n", "is no level parameter"),
        ("from lib.Props nat use ε as e\n\ne : ℕ\ne = ε", "Scope"),
        ("from lib.Props nat use ε as x", "Scope"),
        ("from lib.Props nat ≡ nat use ε", "Scope"),
        ("from lib.Props {0} use ε as e\n\ny : ℕ\ny = e nat", ""),
        ("from lib.Props {A = ℕ} use ε", MISMATCH),
        ("from lib.Props ℕ use ε", MISMATCH),
        ("from lib.Sets use three as s", 2, "RewriteNoOccurrence"),
        ("from lib.Sets use three as s", 3, ""),
        ("from lib.Sets {1} use up as s", 1, "RewriteNoOccurrence"),
        ("from lib.Sets {1} use up as s", 2, ""),
        ("from lib.Shut zero use t, T as U\n", "U.mk"),
        ("from lib.Shut.In use\n", false),
        ("from N use\nuse lib.Props lib.Mon.nat as N\n", true),
        ("from Nope use\n", false),
        ("h : B.Holds\nh = B.holds\n", ""),
        ("h : B.Holds\nh = holds\n", MISMATCH),
        ("h : B.Holds\nh = lib.Own.holds {b}\n", ""),
        ("h : Holds\nh = holds\n", ""),
        ("h : lib.Own.Holds {0}\nh = holds\n", MISMATCH),
        ("h : lib.Own.Holds {a}\nh = holds\n", ""),
        ("H.Answer", "\nmod Answer {w} where\n"),
        ("H.Block", "\nmod _ {w} where\n"),
        ("it zero ≡ it count", "back", "(← lib.Laws.none {a})"),
        ("k : ⦃c : Some⦄ → ℕ\nk ⦃c⦄ = c.n\n\nn : ℕ\nn = k\n", ""),
        ("lib.App.Kid", "mod Kid {a} where\n"),
        ("lib.Ax", "from lib.Base use ℕ\n\naxiom pub ax : ℕ\n"),
        ("lib.Base", BASE),
        ("lib.Brings", "pub use lib.Brought .. as P\n"),
        ("lib.Brought", "pub from lib.Holder .. use Way.ε\n"),
        ("lib.Face", FACE),
        ("lib.Far", FAR),
        ("lib.Few", "pub from lib.Props .. use ε\n"),
        ("lib.Holder", "use lib.Note .. as It\npub use It.P as Way\n"),
        ("lib.LevelsDots", "pub from lib.Levels .. use T, holds\n"),
        ("lib.Mon", MON),
        ("lib.Note", NOTE),
        ("lib.Own", OWN),
        ("lib.Own.Holds {1}", "lib.Own.Holds {1}"),
        ("lib.Own.Holds {a}", "Holds"),
        ("lib.Own.Holds {b}", "B.Holds"),
        ("lib.Pass", "mod Pass {k} where\npub from lib.One use one\n"),
        ("lib.Paths", PATHS),
        ("lib.Paths.P {1} ℕ ℕ", "P ℕ ℕ | from lib.Paths use P"),
        ("lib.Props", PROPS),
        ("lib.Sets", SETS),
        ("lib.Via", "mod Via {k} where\npub use lib.Pass {k} as P\n"),
        ("mod Kid\nuse Kid {0}\n", "means the child module itself"),
        ("module M {a}\n", "stand on a line"),
        ("module {a} where\n", "stand on a line"),
        ("N.◌·◌ N.ε zero ≡ zero", "N.laws", "(N.ε-left)"),
        ("p : (x : X) → O.◌·◌ O.ε x ≡ x\np = O.ε-left\n", ""),
        ("p : (x : X) → O.◌·◌ O.ε x ≡ x\np = ε-left\n", MISMATCH),
        ("p : (x : X) → ε · (ε · x) ≡ x\np x = simp laws\n", ""),
        ("p : (x : X) → ε · x ≡ x\np = lib.Props.ε-left G\n", ""),
        ("p : (x : X) → ε · x ≡ x\np x = rw ε-left refl\n", ""),
        ("p : B.count ≡ zero\np = simp (counts, B.counts)\n", ""),
        ("p : B.count ≡ zero\np = simp B.counts\n", ""),
        ("p : count ≡ zero\np = rw count-zero refl\n", ""),
        ("p : count ≡ zero\np = search count-zero\n", ""),
        ("p : count ≡ zero\np = simp counts\n", ""),
        ("p : N.P.ε ≡ lib.Props.ε nat\np = refl\n", ""),
        ("p : N.P.ε ≡ N.ε\np = refl\n", MISMATCH),
        ("p : twice ε ε ≡ ε\np = simp (twice, ε-left)\n", ""),
        ("p : ε ≡ lib.Props.ε nat\np = refl\n", ""),
        ("p : ℕ\np = ε ⋆ ε\n", "Scope"),
        ("pub from lib.Nope .. use\n", false),
        ("pub from lib.Nope use\n\nu : Unit {0}\nu = tt\n", false),
        ("pub from lib.Own .. use\n", true),
        ("pub from lib.Props nat use ε", "Scope"),
        ("pub use lib.Base hiding (zero)\n", "some of its names"),
        ("pub use lib.Own {0} x as O\n", "binds terms"),
        ("t : at {0} ℕ emp\nt = zero\n", ""),
        ("t : at {a, 0} ℕ emp\nt = zero\n", MISMATCH),
        ("t : at ℕ emp\nt = zero\n", ""),
        ("t : X → X\nt x = twice {0} zero x\n", ""),
        ("u : Unit {0}\nu = tt\n\nfrom lib.First tt tt use\n", false),
        ("up", "zero ≡ U.count", "← U.count-zero"),
        ("Up.it count ≡ zero", "Up.all", "(Up.none, Up.is)"),
        ("use (lib.Own).{holds}\n", "a module is applied as in"),
        ("use lib.Base.{zero, Nope.{}}\n", false),
        ("use lib.Own {0}.{holds}\n", "a module is applied as in"),
        ("use lib.Shut\nfrom lib.Shut zero use t\n", "Shut.T.mk"),
        ("use lib.{Own.{}, Shut.{}}\nuse Prim.{}\n", true),
        ("use root zero\n\nt : ℕ → ℕ\nt = package.root.f\n", ""),
        ("use root zero\n\nt : ℕ\nt = root.f\n", ""),
        ("ε · n ≡ n", None, "Path ℕ (ε · n) n"),
        ("ε · zero ≡ zero", "laws", "(lib.Props.ε-left (other nat))"),
        (applied, "h : F.Holds\nh = up\n", MISMATCH),
        (applied, "h : Holds\nh = lib.Own.holds {ℓ}\n", ""),
        (applied, "h : HoldsUp\nh = lib.Own.holds {ℓ + 1}\n", ""),
        (applied, "h : HoldsUp\nh = lib.Own.holds {ℓ}\n", MISMATCH),
        (applied, "h : Up.Holds\nh = up\n", ""),
        (far, "h : G.Up.Holds\nh = lib.Own.holds {1}\n", ""),
        (far, "h : G.Up.HoldsUp\nh = lib.Own.holds {2}\n", ""),
        (far, "h : G.Up.Up.Holds\nh = lib.Own.holds {2}\n", ""),
        (far, "h : HoldsUp\nh = lib.Own.holds {6}\n", ""),
        (far, "h : HoldsUp\nh = lib.Own.holds {7}\n", MISMATCH),
        (plain, "h : Holds {1}\nh = holds {1}\n", ""),
        (plain, "h : lib.Own.Holds {1}\nh = Face.Up.holds\n", "Scope"),
        (scope.uses).extend(leaves.map(|it| crate::session::entry::GuestUse {
        (super::print::held(&path, stack, None), first.print.text)
        )
        ))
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
        );
        );
        );
        );
        );
        );
        ..GuestScope::default()
        ..GuestScope::default()
        ..leaf
        .into_iter()
        .skip(usize::from(!before))
        // (a constructor and a name to unfold behind names that lack their arguments)
        // (a name that gives no right to unfold does not stand on an `unfolding` line)
        // (a name that passes nothing, behind a module that is applied)
        // (a number stays where the set is taken with no levels)
        // (a variable has the name of the stated line, which is not stated again)
        // (behind a plain row, at moved levels, and an instance)
        // (by two routes it is one name)
        // (constructors of two types share a name, as in the header)
        // (in a block the stated lines make no row of the module's table, and the print says so)
        // (its own levels are inferred, or written alone)
        // (names that other modules pass on with their terms: behind one of two rows for a module, from a private child, by a row)
        // (no name is brought that begins a path)
        // (nor is a private instance looked up for a line)
        // (not where the names of the line do not hold)
        // (the library's name is hidden; a `do` block looks its operator up)
        // (through a module that passes names on)
        // (two blocks bring one name; a line that brings nothing brings the module; an instance stays behind the module's name)
        // (what a public signature may not name, it may not name through a line)
        // (with no levels given, what is passed on as it is takes its own)
        ["(lib.Own) mod Own {ℓ}", "(lib.Dots) use lib.Props .."]
        [("L.Mon", "Mon"), ("L.Base", "ℕ")].map(|(of, it)| m.named(of, &nm(it))[0].global);
        ];
        ];
        ];
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        applied: takes.then(|| (2, at_the_first_plus(0))),
        assert!(
        assert!(admitted, "{text}: {:?}", first.errors);
        assert!(c.accepted(), "{:?}", c.decls);
        assert!(goal.contains(shown) && !goal.contains('‹'), "{goal}");
        assert!(print.contains(part), "{part} in {print}");
        assert!(print.contains(part), "{part} in {print}");
        assert!(said.contains("`U.up`") && !said.contains('‹'), "{said}");
        assert!(said.contains(&format!("`{turned}`")), "{said}");
        assert!(said.contains(given), "{said}");
        assert!(shown.contains(by), "{shown}");
        assert!(shown.ends_with(&format!("`{used}`")), "{shown}");
        assert!(stopped.contains(said), "{header}: {stopped}");
        assert_eq!(
        assert_eq!(
        assert_eq!(both, shown);
        assert_eq!(code, Some("arguments-of-an-import-are-not-there"));
        assert_eq!(forms, (stated, computed, Some(normal)));
        assert_eq!(goal.glued, shown);
        assert_eq!(is, outcome(behind), "{row}");
        assert_eq!(last(text), is, "{text}");
        assert_eq!(refusal(&format!("{HEAD}{header}"), text), "", "{header}");
        assert_eq!(refusal(&format!("{lines}{header}"), &back), "", "{back}");
        assert_eq!(refusal(&header, &back), "", "{header}{back}");
        assert_eq!(refusal(header, &back), "", "{back}");
        assert_eq!(refusal(header, &format!("{block}{text}")), is, "{text}");
        assert_eq!(refusal(header, &text(used)), "", "{used}");
        assert_eq!(refusal(header, &text), "", "{level}");
        assert_eq!(refusal(header, &text), is, "{line}");
        assert_eq!(refusal(header, text), is, "{header}{text}");
        assert_eq!(refusal(nat, &text), "", "{text}");
        assert_eq!(refusal(TERMS, text), is, "{text}");
        assert_eq!(refusal(TWO, &back), "", "{back}");
        assert_eq!(refusal(TWO, text), is, "{text}");
        assert_eq!(refusal(TWO, text), is, "{text}");
        assert_eq!(rests_on, ["lib.Ax.ax"], "{line}");
        assert_eq!(run(text).verdict() == Accepted, admitted, "{text}");
        assert_eq!(said, (module == "H.Block", false), "{print}");
        assert_eq!(warm, statuses(props.into(), None));
        assert_eq!(warm[1], props == PROPS);
        check_with(&entry, "lib.App", &mut resolve, opts)
        checked("", "H.Dots").1,
        checked("", "H.Face").1,
        dots.as_deref(),
        false,
        for form in computed.into_iter().chain([normal]) {
        for goal in ["read", "built"] {
        for part in lines
        for part in parts {
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        if !name.contains('.') {
        if ["H.Answer", "H.Block", "H.Below", "H.Other"].contains(&name) {
        if ["H.Empty", "H.Face", "H.Same"].contains(&name) {
        if k + 1 < UNDER_A_LET.len() {
        if let Some(nth) = ["H.Over", "H.Hole"].iter().position(|it| *it == name) {
        if name != "H.Goals" && name != "H.Twin" {
        if name == "H.Cites" {
        if name == "H.Let" {
        if name == "H.More" {
        if name == "H.Twin" {
        if name == "H.Two" {
        leaf.applied = Some((2, crate::ast::Passes::by([step.clone()])));
        LEFT,
        let (at, mut builder) = (m.stretch(0), m.builder());
        let (at, mut g) = (m.stretch(2 * k), m.builder().group(&[], &[]));
        let (cache, text) = (super::modules::Tree::new("passes-terms", &[]), text.clone());
        let (decls, print) = checked("", module);
        let (lines, text) = super::supposed_lines::lines_and_text(&both);
        let (module, tree) = tree.split_once('|').unwrap_or((tree, tree));
        let (pat, ty_) = (LetBind::Arguments(line), None);
        let (ty, body) = match name {
        let [module, behind, given, names, text] = Vec::from_iter(row.split('|'))[..] else {
        let admitted = first.statuses.iter().all(|it| it.1 == Status::Admitted);
        let all = [
        let all = all.map(|(name, text)| (format!("L.{name}"), text.replace("lib.", "L.")));
        let applied = Some((2, line.gives(takes)));
        let argument = match bare {
        let back = format!("g : ({stated}) → {shown}\ng x = x\n");
        let back = format!("g : {goal}\ng = rw ({turned}) refl\n");
        let back = format!("g : {stated} → {shown}\ng x = x\n");
        let back = format!("g {{b}} : ({stated}) → {text}\ng x = x\n");
        let bare = given.contains('…');
        let block = (builder.module_line(&[level]).module_header(Vec::new(), at)).expect("closes");
        let body = g.lam(vec![LamBind::Name(monoid)], body, at);
        let body = g.let_below_implicits(parts, at);
        let body = m.term(&mut names, &mut g, m.stretch(2 * k + 1), &scope)?;
        let both = super::supposed_lines::glued_with_lines(&c.decls[0].goals[0]);
        let built = match name {
        let c = antt_terms::with_large_stack(move |stack| {
        let c = run(&format!(
        let c = run(&format!(
        let c = run(&format!(
        let c = run(&format!(
        let c = run(&format!(
        let c = run(&format!("{header}\ng : {stated}\ng = ?g\n"));
        let c = run(&format!("{header}\ng {{b}} : {stated}\ng = ?g\n"));
        let c = run(&format!("{header}\n{text}"));
        let c = run(&format!("{HEAD}  g : (xs : L) → {stated}\n  g xs = ?\n"));
        let c = run(&format!("{nat}{}", text.replace('#', "")));
        let c = run(&format!("{TWO}\ng : ({stated}) → {stated}\ng x = ?\n"));
        let c = run_for(&format!("{header}\n{}", text(set)), true);
        let code = it.errors[0].message.matter().map(|it| it.code());
        let dir = cache.path("cache");
        let entry = format!(
        let f = names.given(&nm(&format!("f{k}")), "the host", at)?;
        let f = names.given(&nm(name), "the host", at)?;
        let file = src.join(format!("{}.antt", name.replace('.', "/")));
        let files = [
        let first = super::entry::printed(&path, &text, stack, None, false).expect("driven");
        let forms = (
        let goal = &c.decls.last().expect("g").goals[0];
        let goal = &c.decls[0].goals[0];
        let goal = c.decls.iter().find_map(|d| d.goals.first()?.goal.as_ref());
        let goal = c.decls[0].goals[0].goal.as_ref().expect("a type");
        let goal = format!("{:?}", c.decls.last().expect("g").goals[0]);
        let header = format!("from lib.Base use zero, ◌≡◌\n{line}");
        let header = lines.fold(header, |all, line| format!("{all}{line}\n"));
        let in_l = |text: &str| text.replace("lib.", "L.");
        let is = outcome(module);
        let kinds = c
        let leaves = super::leaves(&["L.Own.{Holds, at, emp, ◌∗◌}"]);
        let leaves = super::leaves(&[tree]).into_iter();
        let level = names.given(&nm("ℓ"), "the host", at)?;
        let line = parts.find_map(|part| match part {
        let line = Var::generated(&mut names, &nm("line"), "the host", at)?;
        let lines = [
        let lines = goal.uses.iter().map(crate::names::use_line);
        let map = Map::from_iter(modules.chain([("lib.Base".into(), BASE.into())]));
        let message = &refused.expect("a name is not in scope").message;
        let module = module.split([' ', '{']).next().expect("a path");
        let module = |k: usize| match k {
        let modules = (0..=depth).map(|k| (format!("lib.F{k}"), module(k)));
        let monoid = Var::given(&mut names, &nm("G"), "the host", at)?;
        let mut g = match name {
        let mut parts = (message.found().iter()).chain(message.advice().into_iter().flatten());
        let mut resolve = MemoryModules(map);
        let mut scope = GuestScope {
        let mut value = g.global(takes, at);
        let name = &name["lib.".len()..];
        let opts = CheckOptions {
        let outcome = |module: &str| {
        let parts = Let {
        let print = printed(&format!("{HEAD}{LINE}{text}"));
        let refused = (c.decls.iter().flat_map(|d| &d.errors).chain(&c.stopped)).next();
        let rests_on = run(line).axioms_rested_on();
        let rests_on = Vec::from_iter(rests_on.iter().map(|it| it.whole_name()));
        let said = (print.contains("read back"), print.contains("left out"));
        let said = c.decls.iter().flat_map(|d| &d.errors).next();
        let said = c.decls.last().expect("f").errors[0].words().into_owned();
        let said = c.decls[0].errors[0].words().into_owned();
        let said = said.expect("a name is not in scope").words();
        let scope = GuestScope {
        let shown = &goal.goal.as_ref().expect("a type").glued;
        let shown = &shown.expect("what simp used").ty;
        let shown = c.info.iter().find(|i| i.ty.starts_with("`simp`: "));
        let shown = format!("{:?}", goal.expect("a type"));
        let shown = goal.goal.as_ref().expect("a type");
        let stopped = format!("{:?}", run(header).stopped);
        let takes = m.parameters_of(module.trim_end_matches('.'));
        let takes = takes.expect("it binds terms");
        let text = format!(
        let text = format!("p : lib.Own.count {{{level}}} ≡ zero\np = simp s\n");
        let text = format!("x : Type 0\nx = ℕ\n\n{line}\n");
        let text = text.replace('#', &line.expect("advised"));
        let text = |list: &str| format!("{head} = simp {list}\n");
        let ty = m.term(&mut names, &mut g, at, &scope)?;
        let warm = statuses(props.into(), Some(room.0.clone()));
        m.submit(&names, &g.function(f, ty).expect("closes"));
        m.submit(&names, &g.function(f, ty).expect("closes"));
        MISMATCH
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
        name: &str,
        Ok(())
        Ok(PluginModule::new(Some(built), Vec::new(), name))
        print.contains(lines) && print.ends_with("goal = ε · ε ≡ ε\n"),
        print.contains(read)
        reads_back(LAWS, &format!("p : {goal}\np"), set, used);
        refusal("mod App {a} where\nfrom lib.Paths {a + 1} use P\n", text),
        refusal("mod App {a} where\nfrom lib.Paths {a} use P\n", text),
        refusal(&format!("{base}from lib.Own use some\n"), text),
        refusal(&format!("{base}from lib.Own {{1}} use some\n"), text),
        said.contains("`Holds {0}`") && said.contains("`Holds {a}`"),
        said.contains("‹out of reach lib.Veil.In.T› {b + 1}"),
        scope.locals.push((nm("G"), monoid));
        Some("pub from a.b .. use y, x\nuse c .. as d\n")
        Some(Child::among(
        std::fs::create_dir_all(src.join(folder)).expect("a folder");
        std::fs::write(file, text).expect("written");
        super::entry::replayed_through_the_builder(&path, &text, stack, None);
        true,
        true,
        true,
        true,
        true,
        true,
        true,
        unreachable!("no module has syntax")
        unreachable!("no module has syntax")
        uses,
        uses: super::leaves(&PROVES).into_iter().map(applied).collect(),
        Vec::from_iter(
        Vec::from_iter(c.group_records.iter().map(|g| g.reads.clone()))
        Vec::from_iter(kinds).join(" ")
        Vec::from_iter(lines.iter().map(|it| it.1)),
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
    "L.Face.Up",
    "L.Face.{count, counts}",
    "L.Twin.{T}",
    "L.Zero.{count-zero}",
    "mod Far {κ} where\npub use lib.Face {κ + 1} as Up\npub use lib.Face {κ} as Same\n";
    (
    (
    (
    (
    (
    (
    (
    (
    ("L.Note.{ε-left}", LEFT, "ε-left", false),
    ("L.Note|L.Props.{ε}", "Mon ℕ → ℕ", "ε", false),
    ("L.Props as N", LEFT, "λ x. N.ε-left x", true),
    ("L.Props.{any}", "Mon ℕ → ℕ", "any.n", true),
    ("L.Props.{laws}", LEFT, "λ x. simp laws", true),
    ("L.Props.{twice}", "Mon ℕ → ℕ → ℕ", "twice {0} ℕ.zero", true),
    ("L.Props.{ε-left}", LEFT, "ε-left", false),
    ("L.Props.{ε-left}", LEFT, "ε-left", true),
    ("L.Props.{ε}", "Mon ℕ → ℕ", "G.e", true),
    ("L.Props.{ε}", "Mon ℕ → ℕ", "let p : ε ≡ ε = ? in ε", false),
    ("L.Props.{ε}", "Mon ℕ → ℕ", "ε", false),
    ) -> Result<(), Refusal> {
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
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // (a `let` outside brackets can stand before no `use`)
    // (a constructor gets nothing from such a name, so it can stand behind one)
    // (a derived name at levels, one of two constructors that share a name behind a stated module, and names that a module passes on at other levels)
    // (a glob leaves out what wants the child's arguments)
    // (a stated line that lacks levels is refused)
    // (a variable hides the argument, so it is left for the match to find)
    // (an inner line brings the constructor with another fixity; a name as written goes before one as computed; an argument that has no text is unfolded away)
    // (at an entry's end an instance that is left out is matched, not looked up)
    // (at other arguments the line's name means something else)
    // (it is checked as the module `A`)
    // (no line can name a definition's own level; a missing clause names the constructor behind its type)
    // (of two modules that take the terms, the one that has the name)
    // (one thing by two ways is one name; what other lines give stays as it is)
    // (the module with `..`, the module behind it, what is given, the names, the text)
    // (through a private line of a module that the host does not state)
    ]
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
    ];
    _ = std::fs::remove_dir_all(&dir);
    all.push(("lib.Use", text));
    all.retain(|it| !it.0.starts_with("lib.App."));
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!print.contains("does not read back"), "{print}");
    assert!(!print.contains("read back"), "{print}");
    assert!(!print.contains("read back"), "{print}");
    assert!(!shown.contains("Q.count"), "{shown}");
    assert!(!with.is_empty() && with == without);
    assert!(again.is_err(), "an entry has one line");
    assert!(c.stopped.is_none(), "{header}{text}: {:?}", c.stopped);
    assert!(matches!(held, Ok(Some(_))), "{first}: {held:?}");
    assert!(print.contains("= H.Goals.built {w}\n"), "{print}");
    assert!(print.contains("\nfrom lib.Dots nat use W\n"), "{print}");
    assert!(run(refused).stopped.is_some());
    assert!(said.contains("lib.Veil.T.mk"), "{said}");
    assert!(shown.contains("‹out of reach lib.Hid.In.L›"), "{shown}");
    assert!(statuses("use H.Empty {0} as goal\n").is_empty());
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!((m.takes("H.Goals"), m.takes("L.Base")), (Some(1), Some(0)));
    assert_eq!(admitted, UNDER_A_LET.map(|it| it.3), "{said:?}");
    assert_eq!(checked("", "H.Cites").0[0].status, Status::Admitted);
    assert_eq!(checked("", "H.Empty").1, "mod Empty {ℓ} where\n");
    assert_eq!(decls[15].goals[0].context.len(), 1);
    assert_eq!(format(&long.replace("\n   ", "")), Some(long));
    assert_eq!(format(&slack.replace('+', " + ")).as_deref(), Some(laid));
    assert_eq!(format(laid).as_deref(), Some(laid));
    assert_eq!(goal.expect("a type").glued, "ε ∘ x ≡ lib.Props.◌·◌ nat x x");
    assert_eq!(goal.glued, "P.ε G ≡ P.ε G");
    assert_eq!(goal.glued, "ε · ε ≡ ε");
    assert_eq!(left_out, UNDER_A_LET.len(), "{under}");
    assert_eq!(lines, ["from lib.Veil {a} use T, Up"]);
    assert_eq!(printed(lines), lines);
    assert_eq!(refusal(&format!("{header}{}\n", lines[0]), &back), "");
    assert_eq!(refusal(globbed, "e : ℕ\ne = f zero\n"), "");
    assert_eq!(refusal(header, "p : first ≡ zero\np = refl\n"), "");
    assert_eq!(refusal(header, text), "");
    assert_eq!(refusal(header, text), "");
    assert_eq!(refusal(header, text), "");
    assert_eq!(refusal(header, text), "");
    assert_eq!(refusal(header, text), "");
    assert_eq!(refusal(through, "e : ℕ\ne = ε\n"), "");
    assert_eq!(refusal(through_a_row, both), "");
    assert_eq!(shown, types);
    assert_eq!(statuses(&as_a(&print, "Below")), [true; 2]);
    assert_eq!(statuses(&as_a(&print, "Over")), [true; 3]);
    assert_eq!(statuses(&as_a(&print, "Twin")), [true; 4]);
    assert_eq!(statuses(text), [true, true, false]);
    assert_eq!(statuses(text), [true, true, false]);
    assert_eq!(statuses(text), [true, true, true, false]);
    assert_eq!(statuses(text), [true; 2]);
    assert_eq!(steps(30), steps(3));
    assert_ne!(checked("", "H.More").0[0].status, Status::Admitted);
    before: bool,
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, Stretch,
    checked("", "H.Lacks");
    checked("", "H.Named");
    checked("", "H.Nor");
    CheckOptions, Checked, Child, MemoryModules, Status, check_with, print_modules,
    const HEAD: &str =
    const HEAD: &str = "from lib.Base use ℕ, zero, suc, ◌≡◌\nfrom lib.Mon use nat\nfrom lib.Props nat use ε, ◌·◌\n\nabbrev pred : ℕ → ℕ\npred zero = zero\npred (suc n) = n\n\nmod _ (n : ℕ) where\n  from lib.Hid {0} (pred (suc n)) use L, ◌∷◌, len, f\n\n";
    const HEAD: &str = "from lib.Base use ℕ, zero, ◌≡◌, refl\nfrom lib.Mon use Mon, nat, other\n";
    const LAWS: &str = "from lib.Base use zero, ◌≡◌, refl\nfrom lib.Mon use nat, other\nmod App {a} where\nfrom lib.Own {0} use count\nfrom lib.Laws {a} use it, all, back\nuse lib.Laws {a + 1} as Up\nuse lib.Props nat as N\nfrom lib.Props (other nat) use ◌·◌, ε, laws\n";
    const LINE: &str = "mod Use {a} {X : Type a} (G : Mon X) where\n";
    const OVER: &str = "from lib.Base use ℕ, ◌≡◌\nfrom lib.Mon use Mon\nmod App (G : Mon ℕ) where\nfrom lib.Props G use ◌·◌, ε, laws\n";
    crate::ast::Passes::new(vec![Some(Level::param(LevelParam(0), n))])
    first
    fn build(&self, _: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
    fn children(&self, name: &str) -> Option<Vec<Child>> {
    fn describe(&self) -> String {
    fn fill<'t>(
    fn format(&self, _: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
    fn module(&self, name: &str) -> Result<PluginModule, String> {
    fn root(&self) -> &str {
    for (goal, set, used) in [
    for (header, said) in [
    for (header, text) in [
    for (header, text, is) in [
    for (k, (tree, ..)) in UNDER_A_LET.into_iter().enumerate() {
    for (line, is) in [
    for (line, level, is) in [
    for (lines, by) in [
    for (lines, stated, shown) in [
    for (module, line) in [
    for (name, text) in all {
    for (set, goal, turned) in [
    for (stated, computed, normal) in [
    for (stated, shown) in [
    for (stated, shown) in [
    for (text, admitted) in [
    for (text, is) in [
    for (text, is) in [
    for (text, is) in [
    for (text, is) in [
    for (text, is) in [
    for (text, parts) in [
    for folder in ["Shut", "Hid", "Veil"] {
    for given in [
    for it in &decls[16..] {
    for leaf in &mut uses[..2] {
    for level in ["c", "d"] {
    for line in ["pub from lib.OnAx use first\n", "pub use lib.OnAx.F\n"] {
    for line in ["use lib.Both\n", "use lib.Both.Q\n"] {
    for name in ["before", "goal'", "proof"]
    for part in [
    for part in ["use Round.Goals as goal\n", "\nuse L.Round {w}\n"] {
    for props in [PROPS, PROPS, &more, PROPS] {
    for row in admitted.iter().chain(&refused) {
    for text in [
    for text in ["f : U → ℕ\nf (U.up x y) = zero\n", "f : U\nf = U.up\n"] {
    g.clause(Lhs::Alias, body, Vec::new(), at);
    GuestUse {
    let (at, mut builder) = (m.stretch(0), m.builder());
    let (at, mut builder) = (Span::new(0, 2), m.builder());
    let (decls, under) = checked("", "H.Let");
    let (held, first) = antt_terms::with_large_stack(move |stack| {
    let (mon, nat) = (header.global(mon, at), header.global(nat, at));
    let (path, name) = ("a.b".repeat(20), "c".repeat(30));
    let (path, text) = (src.join("Use.antt"), text.to_string());
    let [mon, nat] =
    let [with, without] = [true, false].map(|packs| {
    let admitted = [
    let admitted = Vec::from_iter(decls.iter().map(|d| d.status == Status::Admitted));
    let again = builder.module_line(&[]).module_header(Vec::new(), at);
    let applied = "mod App {ℓ} where\nuse F.Up\nfrom Up use holds as up\nuse lib.Face {ℓ ⊔ 2} as F\nfrom lib.Face {ℓ} use Holds, HoldsUp\n";
    let as_a = |print: &str, own: &str| print.replace(&format!("mod {own} "), "mod A ");
    let back = format!("g : ({shown}) → ℕ\ng = asks\n");
    let base = "from lib.Base use zero, ◌≡◌\n";
    let base = "from lib.Base use ℕ, Some\n";
    let block = "mod _ (G : Mon ℕ) where\n  abbrev H : Mon ℕ\n  H = other G\n\n  from lib.Note H use ε, ◌⋆◌\n  from lib.Props G use ◌·◌ as ◌∘◌\n  infixl 9 ◌∘◌\n\n";
    let block = (builder.module_line(&[level]).module_header(Vec::new(), at)).expect("closes");
    let block = block.expect("closes");
    let block = header.module_header(vec![Bind::Named { name, kind, ty }], at);
    let body = m.term(&mut names, &mut g, whole, &scope)?;
    let both = "t : ℕ → ℕ\nt = package.root.f\n\nu : ℕ\nu = root.f\n";
    let c = run(
    let c = run(&format!(
    let c = run(&format!(
    let c = run(&format!("{header}\ng : ℕ\ng = asks ?\n"));
    let c = run(&format!("{header}\n{text}"));
    let c = run(&goal);
    let c = run(text);
    let c = run_for("use lib.Own {0} as O\nuse lib.Base\nuse lib.Dots\n", true);
    let checked = |text: &str, root: &'static str| {
    let classed = "from lib.Base use zero, ◌≡◌\nfrom lib.Sole use sole\nfrom lib.Classed zero use get, classed\n";
    let dir = std::env::temp_dir().join(format!("antt-applied-{}", std::process::id()));
    let dots = format("pub from  a.b  ..  use y ,x\nuse c ..  as  d\n");
    let entry = entry.to_string();
    let f = names.given(&nm("goal"), "the host", at)?;
    let far = "use lib.Far {0} as G\nfrom lib.Far.Same {5} use HoldsUp\n";
    let format = |text: &str| crate::fmt::format(text, antt_terms::StackBudget::UNLIMITED).ok();
    let given = "from lib.Base use ℕ, zero, ◌≡◌\nmod App (g : ℕ → ℕ) (l : (n : ℕ) → g n ≡ n) where\nfrom lib.Given g l use given\n";
    let given = g.local(name, at);
    let globbed = "from lib.Base use ℕ, zero\nmod Over\nfrom Over use *\n";
    let goal = &c.decls[0].goals[0];
    let goal = c.decls.iter().find_map(|d| d.goals.first()?.goal.as_ref());
    let goal = c.decls.last().expect("g").goals[0].goal.as_ref();
    let goal = decls[15].goals[0].goal.as_ref().expect("a type");
    let goal = format!(
    let goal = with_a_hole.goals[0].goal.as_ref().expect("a type");
    let head = g.global(m.parameters_of("L.Props").expect("it binds terms"), at);
    let header =
    let header = "from lib.Base use zero, ◌≡◌, refl\nfrom lib.Past 1 use first\n";
    let header = "from lib.Base use zero, ◌≡◌\n";
    let header = "from lib.Base use ℕ, Some\nfrom lib.Mon use nat\n";
    let header = "from lib.Base use ℕ, Some\nfrom lib.Own {0} use some, some as j\n";
    let header = "from lib.Base use ℕ, Some\nfrom lib.Own {0} use some\n";
    let header = "from lib.Base use ℕ, zero, ◌≡◌, refl\nuse lib.Own {1} as U\nfrom lib.Sets {0} use up, three\n";
    let header = "from lib.Base use ℕ, zero, ◌≡◌\nmod App {a} where\nfrom lib.Over {a} use asks\n";
    let header = "from lib.Base use ℕ, zero\n\nabove : ℕ\nabove = zero\n";
    let header = "from lib.Base use ℕ, ◌≡◌, refl\nfrom lib.Mon use Mon, nat, other\nfrom lib.Props nat use ε\n";
    let header = "from lib.Base use ℕ\nmod App {a} where\n";
    let header = "from lib.Base use ◌≡◌, refl\nmod App {ℓ} {A : Type ℓ} (a : A) where\n";
    let hidden = "p : (G : ℕ) → ε · G ≡ G\np G";
    let kind = crate::ast::BinderKind::Explicit;
    let laid = "from package.a.b {ℓ + 1, 0} use x\nmod M {ℓ} (A : Type ℓ) where\nuse c {ℓ} as d\n\nf : A\nf = x\n";
    let last = |text: &str| {
    let left_out = under.matches("is left out of this print").count();
    let level = names.given(&nm("w"), "the host", at)?;
    let line = m.submit(&names, &g.arguments(value, made).expect("closes"));
    let lines =
    let lines = "pub from lib.Props .. use W, ε\npub use lib.Dots .. as D\n";
    let lines = Vec::from_iter(goal.uses.iter().map(crate::names::use_line));
    let long = format!("from {path} {{ℓ, 0}}\n    {name} {name} use x\n");
    let made = names.generated(&nm("module"), "the host", at)?;
    let made = names.generated(&nm("props"), "the host", at)?;
    let map = Map::from_iter(modules.map(|(name, text)| (name.to_string(), text.to_string())));
    let modules = modules().into_iter();
    let modules = modules.chain([("root", root), ("lib.Row", row)]);
    let more = PROPS.replace("(M : Mon A) where", "(M : Mon A) (a : A) where");
    let mut all = modules();
    let mut g = builder.group(&[], &[&block]);
    let mut g = builder.group(&[], &[&block]);
    let mut header = builder.module_line(&[]);
    let mut lines = Vec::from_iter(c.signatures.sorted().filter(|it| it.0.span.end == 0));
    let mut root = String::new();
    let mut uses = super::leaves(&["L.Props.{ε, ◌·◌}", "L.Base.{◌≡◌}"]);
    let name = Var::given(&mut names, &nm("G"), "the host", at)?;
    let nat = "from lib.Base use ℕ, ◌≡◌\nfrom lib.Mon use nat, Mon\n";
    let param = |k| antt_terms::level::Level::param(antt_terms::level::LevelParam(k), 0);
    let plain = "from lib.Face use Holds, holds\nuse lib.Face\n";
    let print = checked("", "H.Below").1;
    let print = checked("", "H.Goals").1;
    let print = checked("", "H.Other").1;
    let print = checked("", "H.Over").1;
    let print = checked("", "H.Twin").1;
    let print = printed(&format!(
    let read =
    let reads_back = |header: &str, head: &str, set: &str, used: &str| {
    let refused = "mod App (n : Nope) where\npub use lib.Props lib.Mon.nat as N\n";
    let refused = [
    let refused = c.decls.iter().find(|d| d.status != Status::Admitted);
    let room = super::axioms::Room::new("under-a-let");
    let root = "from lib.Base use ℕ\nmod root (j : ℕ) where\n\nabbrev pub f : ℕ\nf = j\n";
    let row = "from lib.Base use zero\npub use root zero\n";
    let said = c.decls[0].errors[0].words();
    let said = format!("{:?}{}", c.decls[0].goals[0], c.decls[1].errors[0].words());
    let said = Vec::from_iter(decls.iter().flat_map(|d| &d.errors).map(|e| e.words()));
    let scope = GuestScope {
    let scope = GuestScope {
    let set = "mod _ {a b} where\n  from lib.Own {b} use count-zero\n  ruleset r = count-zero\n\n";
    let shown = &goal.expect("a goal").glued;
    let shown = &goal.goal.as_ref().expect("a type").glued;
    let shown = format!("{:?}", c.decls.last().expect("g").goals[0].context);
    let slack = "from   package.a.b  {ℓ+1 ,0}  use x\nmod  M  {ℓ}  (A : Type ℓ)  where\nuse c {ℓ}  as  d\nf : A\nf = x\n";
    let src = dir.join("src");
    let stated = "lib.First.first zero zero ≡ zero";
    let statuses = |props: String, dir: Option<std::path::PathBuf>| {
    let statuses = |text: &str| {
    let step = antt_text::show::Step::Terms(line.generated[0].1.0);
    let steps = |depth: usize| {
    let takes = !["Base", "Zero"].contains(&leaf.path[1].canonical());
    let takes = builder.group(&[], &[&block]).parameters(made, at);
    let text =
    let text =
    let text = "abbrev it : A\nit = a\n\nsame : it ≡ a\nsame = refl\n";
    let text = "data C : Type a where\n  b : C\n  l : P b b\n";
    let text = "from L.Base use ◌≡◌, refl\nfrom L.Mon use nat, other\nfrom H.Dots nat use ε, P.ε as e\n\np : ε ≡ L.Props.ε (other nat)\np = refl\n\nq : e ≡ L.Props.ε nat\nq = refl\n\nno : e ≡ ε\nno = refl\n";
    let text = "from L.Mon use nat, other\nfrom H.Over nat use goal\n\nt : goal\nt = L.Props.ε-left nat (L.Props.ε nat)\n\nno : goal\nno = L.Props.ε-left (other nat) (L.Props.ε (other nat))\n";
    let text = "from lib.Base use ℕ, ◌≡◌\n\nd : Type 1\nd = Type 0\n\nuse lib.Own {0} as Q\n\nmod _ (y : ℕ) where\n  use lib.Face {0} as Q\n\n  g : (n : ℕ) → lib.Own.count {0} ≡ n\n  g n = ?\n";
    let text = "k : ⦃c : Some⦄ → ℕ\nk ⦃c⦄ = c.n\n\nfrom lib.Own {1} use some\n\nn : ℕ\nn = k\n";
    let text = "k : ⦃c : Some⦄ → ℕ\nk ⦃c⦄ = c.n\n\nn : ℕ\nn = k\n";
    let text = "mod A {a} where\nuse H.Goals {a + 1} as goal\nfrom H.Face {a} use holds\n\nr : goal.read\nr = holds\n\nb : goal.built\nb = holds\n\nno : goal.read\nno = L.Own.holds {a}\n";
    let text = "p : submodule ≡ suc zero\np = refl\n";
    let text = "T : ⦃c : Some⦄ → Type 0\nT = ℕ\n\nfrom lib.Props nat use any\n\nmod _ (x : T) where\n  y : T\n  y = x\n";
    let text = format!(
    let through =
    let through_a_row = "from lib.Base use ℕ\nuse lib.Row.root\n";
    let twice = "p : g (g zero) ≡ zero\np";
    let ty = g.universe(Level::num(0), at);
    let ty = header.app(mon, Argument::Explicit(nat), at);
    let types = "T → T.Below (λ x. ℕ) lib.Veil.T.mk → Up → lib.Veil.Zero → ℕ";
    let used = "(lib.Classed.got 0 ⦃c = sole⦄)";
    let value = g.app(head, Argument::Explicit(given), at);
    let whole = m.stretch(nth);
    let with_a_hole = checked("", "H.Hole").0.pop().expect("goal");
    lines.retain(|it| ["Own", "Base", "Dots"].iter().any(|of| it.1.contains(of)));
    m.comment("over a monoid")?;
    m.submit(&names, &g.function(f, ty).expect("closes"));
    m.submit(&names, &takes.expect("closes"));
    mut m: Filling<'_, 't>,
    mut m: Filling<'_, 't>,
    mut names: NameTable<'_, 't>,
    mut names: NameTable<'_, 't>,
    nth: usize,
    Ok(())
    Ok(())
    Ok(())
    PROVES[1],
    reads_back(classed, "p : get ≡ sole.n\np", "classed", used);
    reads_back(given, twice, "given", "(lib.Given.once g l)");
    reads_back(OVER, hidden, "laws", "(lib.Props.ε-left)");
    refused.map_or(String::new(), |d| d.errors[0].kind.name())
    run_for(entry, false)
    std::fs::write(dir.join("antt-project.json"), "{\"name\": \"lib\"}").expect("written");
    std::fs::write(src.join("Lib.antt"), root).expect("written");
    use antt_terms::level::{Level, LevelParam};
    use crate::build::{Argument, Bind, Var};
    use crate::build::{Argument, LamBind, Let, LetBind, Var};
    use crate::session::Verdict::Accepted;
    vec![
    vec![Some(param(0)), Some(param(1))]
    WithPlugins,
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
    })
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
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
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
#[track_caller]
) -> Result<(), Refusal> {
) -> Result<(), Refusal> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A file's `mod … where` line, and `use` lines that apply a module.
/// `Holds` and `holds` show their level nowhere. `count` is shut, and `count-zero` is all that is known of it.
/// `leaf` at the first level, if its module takes one.
/// `mod Over (G : Mon ℕ) where`, `from L.Props G use ε, ◌·◌`, and `goal`, the `nth` stretch, which is read under that line.
/// A block's line hides a module's name also where it gives another module the same levels.
/// A plug-in that builds `H.Goals`, a `mod … where` line over `ℓ` with two abbreviations of `L.Own.Holds {ℓ}`, and `H.Face`, such a line and a `use` line alone.
/// A statement by a stated line's name and a proof by a set, under a `mod … where` line; with a declaration `before` it, or none.
/// A tree whose module is given `G`, a type, a term that is read under `λ G`, and whether it has the type. The last three are given another module's arguments, a blank, and nothing.
/// Each module passes two terms on, each over both of its parameters.
/// The advised line is put in where `#` stands.
/// The kind of the first refusal among the declarations of `header` and `text`; empty if all are admitted.
/// The lines through which a name passes terms are read alike with a record pack and without ([`crate::incr::key::is_as_hashed`]).
/// The print of `text`, driven through an entry as `lib.Use`. The text is admitted whole, the builder makes the same groups, and the print reads back.
];
];
const AROUND: &[&str] = &["L.Props as P", "L.Base.{ℕ, ◌≡◌}", "L.Mon.{Mon, nat, other}"];
const BASE: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ {a} : {A : Type a} → A → A → Type a\n◌≡◌ {A = A} x y = Path A x y\n\nabbrev pub refl {a} : {A : Type a} → {x : A} → x ≡ x\nrefl {x = x} = λ i. x\n\npub record Some : Type 0 where\n  pub n : ℕ\n";
const FACE: &str = "mod Face {κ} where\npub from lib.Own {κ} use Fml, Holds, holds\npub from lib.Own {κ + 1} use Holds as HoldsUp, count, counts\npub use lib.Own {κ + 1} as Up\n";
const FAR: &str =
const LEFT: &str = "(G : Mon ℕ) → (x : ℕ) → P.◌·◌ G (P.ε G) x ≡ x";
const MISMATCH: &str = "TypeMismatch";
const MON: &str = "from lib.Base use ℕ, zero, ◌≡◌, refl\n\npub record Mon {ℓ} (A : Type ℓ) : Type ℓ where\n  pub e : A\n  pub op : A → A → A\n  pub left : (x : A) → op e x ≡ x\n\nabbrev pub nat : Mon ℕ\nnat = record { e = zero; op = λ a b. b; left = λ x. refl }\n\npub other {ℓ} : {A : Type ℓ} → Mon A → Mon A\nother m = m\n";
const NOTE: &str = "from lib.Mon use Mon, other\nmod Note {k} {Y : Type k} (T : Mon Y) where\npub from lib.Props (other T) use ε, ε-left, laws, ◌·◌ as ◌⋆◌\npub use lib.Props T as P\n\ninfixr 3 ◌⋆◌\n";
const OWN: &str = "mod Own {ℓ} where\nfrom lib.Base use ℕ, zero, ◌≡◌, refl, Some\n\ninstance pub some : Some\nsome = record { n = zero }\n\npub data Fml : Type (ℓ + 1) where\n  emp : Fml\n  all : (A : Type ℓ) → (A → Fml) → Fml\n  sep : Fml → Fml → Fml\n\ninfixl 6 ◌∗◌\nabbrev pub ◌∗◌ : Fml → Fml → Fml\na ∗ b = sep a b\n\nabbrev pub at {κ} : Type κ → Fml → Type κ\nat A f = A\n\npub record Box : Type (ℓ + 1) where\n  pub it : Fml\n\npub Holds : Type 0\nHolds = ℕ\n\npub holds : Holds\nunfolding Holds\nholds = zero\n\npub count : ℕ\ncount = zero\n\npub count-zero : count ≡ zero\nunfolding count\ncount-zero = refl\n\npub ruleset counts = count-zero\n";
const PATHS: &str = "mod Paths {k} where\n\nabbrev pub P : {A : Type k} → A → A → Type k\nP {A = A} x y = Path A x y\n";
const PROPS: &str = "from lib.Base use ◌≡◌, Some, zero\nfrom lib.Mon use Mon\nmod Props {ℓ} {A : Type ℓ} (M : Mon A) where\n\ninfixl 7 ◌·◌\npub ◌·◌ : A → A → A\nx · y = M.op x y\n\npub ε : A\nε = M.e\n\npub ε-left : (x : A) → ε · x ≡ x\nunfolding ◌·◌ ε\nε-left x = M.left x\n\npub data W : Type ℓ where\n  w : A → W\n\npub record R : Type ℓ where\n  pub it : A\n\nabbrev pub twice {κ} : {B : Type κ} → B → A → A\ntwice b x = x · x\n\ninstance pub any : Some\nany = record { n = zero }\n\npub ruleset laws = ε-left\n";
const PROVES: [&str; 2] = ["L.Own.{count, counts}", "L.Base.{zero, ◌≡◌}"];
const READ: &str = "at (at {0} Holds emp) (emp ∗ emp)";
const SETS: &str = "mod Sets {κ} where\nfrom lib.Own {κ + 1} use count-zero\nuse lib.Own {3} as T\n\npub ruleset up = count-zero\n\npub ruleset three = T.count-zero\n";
const TERMS: &str = "from lib.Base use ℕ, zero, ◌≡◌, refl, Some\nfrom lib.Mon use Mon, nat, other\nmod App {a} {X : Type a} (G : Mon X) where\nfrom lib.Props {a} G use ◌·◌, ε, ε-left, W, w, R, twice, laws, any\nuse lib.Props (other G) as O\nuse lib.Note nat as N\n";
const TWIN: &str = "T.Below (λ _. T) T.c";
const TWINS: [&str; 5] = [
const TWO: &str = "from lib.Base use ℕ, zero, ◌≡◌, refl\nmod App {a b} where\nfrom lib.Own {a} use Fml, emp, ◌∗◌, at, Box, Holds, holds, count, count-zero, counts\nuse lib.Own {b} as B\n";
const UNDER_A_LET: [(&str, &str, &str, bool); 19] = [
fn a_goal_is_not_shown_behind_a_name_that_a_block_has_given_to_another_module() {
fn a_goal_is_not_written_by_a_name_that_lacks_its_arguments() {
fn a_goal_is_written_by_the_names_that_pass_its_levels_and_reads_back() {
fn a_hosts_modules_are_taken_at_levels_and_its_leaves_give_them() {
fn a_line_among_declarations_holds_to_the_end_of_its_block() {
fn a_line_hides_an_instance_with_its_name() {
fn a_module_rests_on_the_axioms_among_the_arguments_that_it_passes_on() {
fn a_module_with_two_dots_is_given_what_the_module_behind_it_is_given() {
fn a_name_means_its_item_at_the_levels_of_the_line_that_brought_it() {
fn a_name_means_its_item_at_the_terms_of_its_line() {
fn a_name_that_passes_terms_reads_the_same_with_packs_and_without() {
fn a_path_constructor_is_stated_by_a_name_that_passes_its_level() {
fn a_refusal_names_a_constructor_behind_its_type_where_no_path_leads_to_it() {
fn a_tactic_takes_a_lemma_and_a_set_at_those_levels() {
fn a_use_through_many_modules_costs_no_more_than_through_few() {
fn a_whole_path_means_the_same_below_a_line() {
fn an_answer<'t>(
fn an_instance_is_looked_up_at_those_levels() {
fn an_instance_of_a_line_is_found_in_the_parameters_of_a_block_below_it() {
fn an_instance_stays_while_another_name_means_it() {
fn applied(leaf: GuestUse) -> GuestUse {
fn arguments_are_passed_on_under_a_dimension_and_past_a_module_that_does_not_use_its_own() {
fn at_the_first_plus(n: u32) -> crate::ast::Passes {
fn both_levels() -> Vec<Option<antt_terms::level::Level>> {
fn both_lines_are_laid_out_once_and_for_all() {
fn lines_of_the_header_that_wait() {
fn lines_that_are_refused() {
fn lines_that_give_terms_are_printed_and_read_back() {
fn modules() -> Vec<(&'static str, &'static str)> {
fn over_a_monoid<'t>(
fn printed(text: &str) -> String {
fn refusal(header: &str, text: &str) -> String {
fn run(entry: &str) -> Checked {
fn run_for(entry: &str, record_info: bool) -> Checked {
fn the_advice_to_turn_a_member_of_a_set_passes_its_levels() {
fn the_line_that_is_advised_for_a_name_applies_its_module() {
fn the_lines_under_a_goal_give_the_levels_that_no_argument_tells() {
fn the_members_that_simp_used_are_shown_at_what_the_line_passes_and_read_back() {
fn the_module_line_takes_parameters() {
fn the_name_of_a_module_hovers_as_its_line() {
fn the_path_of_an_empty_group_is_read() {
fn under_a_let<'t>(mut m: Filling<'_, 't>, mut names: NameTable<'_, 't>) -> Result<(), Refusal> {
fn what_a_block_binds_does_not_leave_it_through_a_set() {
fn what_a_goal_computes_to_is_written_by_the_names_of_its_lines() {
fn what_a_module_passes_on_is_taken_at_the_levels_that_its_lines_compose_to() {
fn what_a_private_module_has_is_written_by_a_line_that_applies_whoever_passes_it_on() {
fn what_stands_under_a_hosts_let_goes_with_the_modules_line() {
impl Plugin for Host {
struct Host;
use crate::build::{Level, Lhs, Node};
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::names::NameTable;
use crate::plugin::{
use crate::session::entry::{GuestScope, GuestUse, LeafForm, UseLine};
use crate::session::{
use crate::span::Span;
use std::sync::Arc;
use super::nm;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
};
