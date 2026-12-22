









































































































































































































































































































































































                        if d.errors[0].message.finding().contains(&format!("{name} ({describe})"))
                    "{what}: {}: {:?}",
                    [crate::elab::error::Related::Introduced { name, describe, .. }]
                    antt_terms::store::Limits::on(stack).with_max_steps(200_000),
                    antt_terms::store::Limits::on(stack).with_max_steps(20_000),
                    antt_terms::store::Limits::on(stack).with_max_steps(20_000),
                    antt_terms::store::Limits::on(stack).with_max_steps(20_000),
                    d.errors
                    d.errors[0].related.as_slice(),
                    d.name,
                    d.status,
                    Status::Admitted,
                 abbrev wind : N → B → B\nwind zero b = b\nwind (suc n) b = wind n b\n\n\
                 asks : (e : Eq B ({it}) tt) (b : B) → ⦃i : I (k e b)⦄ → B\n\
                 asks e b ⦃i⦄ = by (k e (wind ({two}suc zero{close}) b))\n"
                 record I (v : B) : Type 0 where\n  it : B\n\nby : (v : B) → ⦃i : I v⦄ → B\nby v ⦃i⦄ = i.it\n\n\
                !e.words().contains("In plain terms"),
                "abbrev d{i} : {ty}\nd{i} A f a y = f (d{0} A f a y) (d{0} A f a y)\n",
                "abbrev two : N → N\ntwo zero = zero\ntwo (suc n) = suc (suc (two n))\n\n\
                "B".to_string()
                "it stopped while comparing two types, and had gone on to compute `{one}` and `{other}`: the first two calls of one definition whose arguments it did not find equal and whose comparison a second run did not finish in N steps ("
                "{at} : (x : C ℕ) → P (Pad n{size} x × {ty} × ℕ)\n{at} x = p\n\
                "{began}{the_two}: the first two calls of one definition"
                "{d:?}"
                "{d:?}"
                "{n}: {:?}",
                "{text}: {}",
                "{what}: no fA in the report"
                && it.1.contains("`abbrev both_composite : Wp → Wp → Wp`")
                && said.contains(&format!("the text at {line}:7–{line}:9")),
                &s,
                &s,
                &s,
                &src,
                (0..n).map(|k| format!("let e : Id (Type 1) a{k} (a{0} → a{0}) = refl in ", k + 1)),
                ),
                ),
                ),
                ),
                ),
                );
                .all(|o| o.note.as_ref().is_some_and(|n| n.contains("`search L`")))
                .clone()
                .clone()
                .clone();
                .collect::<Vec<_>>()
                .contains("implicit field {n} of constructor `tag`")
                .contains(&format!("no implicit argument `{x}` is expected here")),
                .decls
                .describe
                .expect("test")
                .expect("test")
                .expect("two")
                .find(|d| d.name == "test")
                .find(|d| d.name == "test")
                .find(|d| d.name == "two")
                .iter()
                .iter()
                .iter()
                .join("\n")
                _ => unreachable!("asked for a sort"),
                abbrev p : Id (T (five + pow2 20)) (T' (ten + pow2 20))\np = rfl\n";
                abbrev same : (t : ℕ) → Id (dbl t + pow2 20) (dbl t + pow2 20)\nsame t = rfl\n\
                abbrev stuck : Id (dbl (pow2 20) + pow2 20) (dbl (pow2 20) + pow2 20)\nstuck = same _\n";
                abbrev t : (A : Type 0) (f : A → A → A) (e : (x : A) → x ≡ x) (a : A) → A\nt A f e a =\n";
                abbrev use2 : {F : ℕ → ℕ → ℕ} → ((m : ℕ) → Id (F m zero) (g m 20)) → ((n p : ℕ) → Id (F n p) (gg n p)) → ℕ\n\
                antt_terms::store::Limits::on(stack).with_max_steps(200_000),
                antt_terms::store::Limits::on(stack).with_max_steps(steps),
                assert_eq!(
                c.decls.iter().any(|d| d.name == "fA"),
                crate::session::CheckOptions::under(
                crate::session::CheckOptions::under(
                crate::session::CheckOptions::under(
                crate::session::CheckOptions::under(
                d.status == Status::Admitted && d.steps.elaboration < 20_000,
                decls.iter().map(|d| d.name.as_str()).collect::<Vec<_>>()
                e.words()
                format!("abbrev D{i} : ℕ → Type 0\nD{i} n = D{} n\n", i + 1)
                format!("abbrev D{i} : ℕ → Type 0\nD{i} n = E2 (big sixteen (elim c [ zero ↦ zero | suc k ↦ k ])) n\n")
                format!("L{}", i - 1)
                format!("{head}T{k} A a = (b : A) × T{j} A b × ((d : A) → T{j} A d)\n")
                i - 1
                if &src[at.start as usize..at.end as usize] == "?"
                if name == "?ℓ0" && src[at.start as usize..at.end as usize].starts_with('U')
                KernelRef::Sort(sort) => (row, sort),
                lambdas += usize::from(matches!(ts.get(t), antt_terms::syntax::Tm::Lam(..)));
                let (head, j) = (head(k), k - 1);
                let memo = &mut NodeMemo::default();
                limits.with_max_steps(100_000_000).with_max_bytes(1 << 23),
                links.reverse();
                map_term(ts, s, t, Some(memo), &mut |_, _, _| None, &mut |_, _| None)
                matches!(d.status, Status::Admitted | Status::Axiom),
                panic!("{name}: {:?}", c.decls.last().map(|d| &d.errors))
                t = ts.add(Tm::Lam(x, t));
                ts.each_child(t, &mut |part| todo.push(part));
                t{order}_{size} : ℕ\nt{order}_{size} = all (λ (j : ℕ). {at} _) (pad n{size}, {refls}zero)\n"
                use2 a b = zero\nabbrev q : ℕ\nq = use2 (λ m. rfl) (λ n p. rfl)\n";
                || matches!(
               abbrev stuck : Id (g3 7 5 20) (g3 7 5 20)\nstuck = same _ _\n";
             abbrev after : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ\nafter f g = λ x. f (g x)\n\n\
             abbrev h : ℕ → ℕ → L → L\nh zero y l = l\nh (suc n) y l = both (h n y (one l)) (h n y (two l))\n\n\
             abbrev idCtx : (x y : Pt) → Pt\nidCtx = λ x y. {}pt\n",
             abbrev len : ℕ\nlen = {}\nabbrev v : Vec ℕ len\nv = {}\n",
             abbrev m : ℕ\nm = {}\nabbrev n : ℕ\nn = {}\nabbrev wrong : Id m n\nwrong = rfl\n",
             abbrev mul : {{A : Type 0}} ⦃m : Op A⦄ → A → A → A\nmul ⦃m⦄ a b = m.op a b\n\n\
             abbrev pub start : (k : ℕ) → Owes (pow2 k) (pow2 k) (pow2 (suc k))\nstart k = record { owes = rfl }\n\
             abbrev pub start : (k : ℕ) → Owes (pow2 k) ({own}) (pow2 k) (pow2 (suc k))\nstart k = record {{ owes = rfl }}\n\
             abbrev pub «use» : {t b : ℕ} → Owes t (pow2 21) b → ℕ\n«use» h = zero\nabbrev pub bad : ℕ\nbad = «use» (start 20)\n",
             abbrev pub «use» : {{t b : ℕ}} → Owes t ({expected}) (pow2 21) b → ℕ\n«use» h = zero\nabbrev pub bad : ℕ\nbad = «use» (start 20)\n"
             abbrev same : (t : ℕ) → Id (dbl t + pow2 20) (dbl t + pow2 20)\nsame t = rfl\n\
             abbrev stuck : Id (dbl (pow2 20) + pow2 20) (dbl (pow2 20) + pow2 20)\nstuck = same _\n",
             abbrev T : Type 0\nT = {binders}Pt\n"
             data Dm : Wp → Type 1 where\n  ret : Dm (λ k. k zero)\n  both : {{v u : Wp}} → Dm v → Dm u → Dm (λ k. v k × u k)\n\n\
             data Fn (A : Type 0) : (A → A) → Type 0 where\n  fn : (f : A → A) → Fn A f\n\n{above}\n\
             drop : {{f : ℕ → ℕ}} → Fn f → ℕ\ndrop a = zero\n\n\
             drop : {{f : ℕ → ℕ}} → Fn ℕ f → ℕ\ndrop a = zero\n\nt : (h : ℕ → ℕ) → Fn ℕ h → ℕ\nt h d = drop ({}d{})\n",
             instance abbrev nat : Op ℕ\nnat = record {{ op = λ a b. a }}\n\n\
             let m : Type 0 = _ in let e : Id (Type 0) m ({}z{}) = refl in let k : m → m = λ x. x in zero\n",
             mkM {names} r = record {{ m = rfl }}\nabbrev bad : M {expected} (pow2 21)\nbad = mkM {own} (pow2 20)\n"
             run : {{v : Wp}} → Dm v → ℕ\nrun a = zero\n\nt : ℕ\nt = run ({}ret{})\n",
             seq : {{A : Type 0}} ⦃m : Op A⦄ {{f g : A → A}} → Fn A f → Fn A g → Fn A ({composite})\nseq a b = fn _\n\n\
             seq : {{f g : ℕ → ℕ}} → Fn f → Fn g → Fn {composite}\nseq a b = fn _\n\n\
             t : (h : ℕ → ℕ) → Fn h → ℕ\nt h d = drop ({}d{})\n",
             t : L\nt = let m : L = _ in let e : (y : ℕ) → Id L m (h {n} y nil) = λ y. refl in m\n"
             t u c z = let g : Type 0 → Type 0 = _ in let e : (y : Type 0) → Id (Type 0) (g y) (c y y) = λ y. refl in \
             {holds}(_ : Holds {first} m zero) {holds}(_ : Holds s t m zero) {holds}→ ℕ\n"
            !e.message.finding().contains("a possible cause"),
            "  let x{i} : A → A = λ z. f (x{} z) (x{} (f a z)) in\n",
            " is not yet determined — it mentions ?ℓ0 (the universe level `ℓ` of `LU` in the type that constructor `lu` states for itself); put `lu …` where its data type is known (a signature, an argument of known type, a typed `let`)",
            " is not yet determined — it mentions ?ℓ1 (the universe level of the `LW` that the implicit argument {A} of `id` was refined to, at its level parameter `ℓ`), a part of ?0 (the implicit argument {A} of `id`); give that argument as `id {A = …}`",
            " zero".repeat(n)
            "(H : Type 0) (k n : ℕ) → H → P k n".into(),
            "(h : ℕ → One) (n : ℕ) (r : Of (h n)) (w : Of (record {}) → ℕ) → P (w r) n".into(),
            "(k n : ℕ) (φ : 𝔽) (w : Q k) → Q k [ φ ↦ w ]",
            "(k n : ℕ) → Fin n → P k n".into(),
            "(k n m : ℕ) (e : Path ℕ (second n k) m) → P (at0 (λ i. e i)) n".into(),
            "(n : ℕ) (h : Loop n) → P (at0 (λ i. h.loop i)) n",
            "(n : ℕ) (r : D n) (h : Q (after (two_to 30) n)) → P (const r h) n".into(),
            "(n : ℕ) (r : D n) (h : Q (after (two_to 30) n)) → P r n".into(),
            "(n : ℕ) (r : D n) (s : D r) → P s n".into(),
            "(n : ℕ) (r : D n) (y : Path ℕ r r) (R : ℕ → ℕ → Path ℕ r r → Type 0) → R (at0 (λ i. y i)) n y".into(),
            "(n : ℕ) (r : D n) → ((y : Path ℕ r r) → P (at0 (λ i. y i)) n)".into(),
            "(n : ℕ) (r : D n) → P r n".into(),
            "(n : ℕ) (R : List (Path ℕ n n → ℕ) → ℕ → Type 0) → R ((λ y. at0 (λ i. y i)) ∷ nil) n",
            "(n m : ℕ) (e : Path ℕ n m) (f : Path ℕ (e 0) m) → P (at0 (λ i. f i)) n",
            "(n m : ℕ) (e : Path ℕ n m) → Q (at0 (λ i. e i))",
            "(n m : ℕ) (h : (z : ℕ) → Path ℕ n z) → P (at0 (λ i. h m i)) n",
            "(r : Two) (e : Path ℕ r.fst r.snd) → P (at0 (λ i. e i)) r.fst",
            "(r : Two) (k : D r.fst) → Path ℕ r.fst k → P k r.fst".into(),
            ")".repeat(2000)
            ")".repeat(25)
            ")".repeat(400)
            ")".repeat(400),
            ")".repeat(n)
            "../../../../fixtures/surface/accept/core/AKeptQuestionIsClosedOverLetsAsElaborated.antt"
            "../../../../fixtures/surface/accept/core/AKeptQuestionUnderALetWhoseTypeNamesTheLetsAbove.antt"
            "../../../../fixtures/surface/accept/core/AKeptQuestionUnderATupleLetOfTheLetsAbove.antt"
            "../../../../fixtures/surface/accept/core/AKeptQuestionUnderLetsOfWhichOnlyTheTypesNameTheLetsAbove.antt"
            "../../../../fixtures/surface/reject/core/AMismatchBeneathTwentyBlanksIsTold.antt"
            "../../../../fixtures/surface/reject/core/AMismatchBeneathTwentyBlanksIsToldInnermostFirst.antt"
            ": on the face `i = 0` the case `k (dm c i) a` gives",
            "?0 (`_`)",
            "?1 (the argument `A` of `List` in the implicit argument {A} of `id0` (a `List`, since constructor `nil` is checked against it)) is not determined; give the implicit argument {A} of `id0` in full, as `id0 {A = …}`, or bind the expression with a typed `let`",
            "?ℓ0 (the level argument {ℓ} of `U`)",
            "\
            "\
            "`dbl (pow2 20) + pow2 20` and `dbl ?0 + pow2 20`: the first two calls of one definition whose arguments it did not find equal and whose comparison a second run did not finish in N steps (`?0` in them was still open: write it first, and antt can compare their arguments; if other arguments differ, the mistake may be there)"
            "`{one}` and `{other}`: the first two calls of one definition whose arguments it did not find equal and whose comparison a second run did not finish in N steps (calls with different arguments can still be equal: if these two should be, a lemma can say so without computing them; if they should not, the mistake may be there)"
            "a level argument after the name",
            "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\
            "abbrev Eq {{ℓ}} : {{A : Type ℓ}} → A → A → Type ℓ\nEq {{A = A}} a b = Id A a b\n\ndata Pt : Type 0 where\n  pt : Pt\n\n\
            "abbrev f : (A : Type 0) → ℕ → ℕ → D → ℕ\nf A k a (df n) = suc n\nf A k a (dl n i) = n\n",
            "abbrev f : D → ℕ × ℕ → ℕ\nf (df n) (a , b) = a\nf (dl n i) (a , b) = suc a\n",
            "abbrev f : D → ℕ → ℕ\nf (df n) b = suc b\nf (dl n i) b = b\n",
            "abbrev f : D → ℕ\nf (df n) = suc n\nf (dl n i) = n\n",
            "abbrev f : Susp → ℕ → ℕ\nf north k = k\nf south k = suc k\nf (merid b i) k = k\n",
            "abbrev f : Susp → ℕ\nf north = zero\nf south = suc zero\nf (merid b i) = zero\n",
            "abbrev f : ℕ → D → ℕ\nf a (df n) = a\nf a (dl n i) = suc a\n",
            "abbrev id {{ℓ}} : {{A : Type ℓ}} → A → A\nid a = a\n\ndata Pt : Type 0 where\n  pt : Pt\n\n\
            "abbrev k : Di false → ℕ → ℕ\nk dn a = inc a\nk ds a = a\nk (dm c i) a = a\n",
            "abbrev k : Di false → ℕ\nk dn = inc zero\nk ds = zero\nk (dm c i) = zero\n",
            "abbrev k : Susp → ℕ → ℕ\nk north a = inc (inc a)\nk south a = inc a\nk (merid c i) a = a\n",
            "abbrev k : ℕ → Di false → ℕ\nk a dn = inc a\nk a ds = a\nk a (dm c i) = a\n",
            "abbrev k : ℕ → Susp → ℕ\nk a north = inc a\nk a south = a\nk a (merid c i) = a\n",
            "abbrev lv {{ℓ}} : {{A : Type ℓ}} → A → ℕ → ℕ → ℕ\nlv a x y = x + y\n\
            "abbrev m : ℕ\nm = pow2 21\nabbrev p : Id m (pow2 20)\np = rfl\n",
            "abbrev p : Id (id {A = ℕ → ℕ} (λ x. x + pow2 20) five) (id (pow2 20 + ten))\np = rfl\n",
            "abbrev P : ℕ → Type 0\nP n = Id (pow2 (n + 20)) (pow2 (n + 20))\nabbrev x : P 1 → P 2\nx h = h\n",
            "abbrev pub ign : ℕ → ℕ → ℕ\nign b n = n\npub record Owes (t c r b : ℕ) : Type 0 where\n  pub owes : Id (t + r) b\n\
            "abbrev wrong : Id (pow2 (ten + ten) + 2731) (pow2 (ten + ten) + 2730)\nwrong = rfl\n",
            "abbrev {m} : ℕ\n{m} = {sum} + 2731\nabbrev n : ℕ\nn = {sum} + 2730\nabbrev wrong : Id {m} n\nwrong = rfl\n"
            "abbrev {name} : Type 0\n{name} = (a b c d e f g h : ℕ) (s t : ℕ → ℕ) (m : (l : ℕ) → Slot {slot} l) \
            "and had gone on to compute `g m 20` and `g m 19`, in a comparison that it had put off and was running again, about the text at {line}:16–{line}:19: the first two calls of one definition"
            "at (λ x. let a : ℕ = _ in R a (after a m) x) n u".into(),
            "at (λ x. P _ x) (e 0) u".into(),
            "at (λ x. P _ x) r.fst u",
            "at (λ x. P _ x) r.fst u".into(),
            "at (λ x. R _ _ x) n u".into(),
            "at (λ x. R _ x) n u",
            "at _ n u",
            "at _ n u",
            "atField",
            "atLate",
            "atLate",
            "atLateField",
            "atLateOp",
            "atMentioned",
            "atOp",
            "atOp",
            "atOpenedOp",
            "atPart",
            "axiom {name} : {{M : Type 0}} (h : ℕ → F zero) (z : ℕ → C ℕ) (e : ℕ → G zero) → ((j : ℕ) → Id (Type 0) M ({first}{unread} × {rest})) → {to_tell}\n"
            "bad",
            "beneath (Path ℕ r r) (λ x. P _ x) n u".into(),
            "blank",
            "both (Path ℕ r r) (λ x z. R _ x z) n y u".into(),
            "both ret (".repeat(2000),
            "computed as far as they go, the two values are `a` (found) and `suc (suc a)` (required): on the face `i = 0` the case `k (merid c i) a` gives `a`",
            "computed as far as they go, the two values are `a` (found) and `suc a` (required): on the face `i = 0` the case `k a (merid c i)` gives `a`, where `inc a` is wanted",
            "computed as far as they go, the two values differ only where one has `0` (found) and the other has `1` (required): on the face `i = 0` the case `k (dm c i)` gives",
            "computed as far as they go, the two values differ only where one has `a` (found) and the other has `(suc a)` (required): on the face `i = 0` the case `k a (dm c i)` gives",
            "data D : Bool → Type 0 where
            "data D : Bool → Type 0 where
            "data S¹ : Type 0 where
            "data Vc : ℕ → Type 0 where
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata L : Type 0 where\n  nil : L\n  one : L → L\n  two : L → L\n  both : L → L → L\n\n\
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)\n\
            "data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev Wp : Type 1\nWp = (ℕ → Type 0) → Type 0\n\n{other}\
            "data ℕ : Type 0 where\n  zero : ℕ\n\ndata Fn : (ℕ → ℕ) → Type 0 where\n  fn : (f : ℕ → ℕ) → Fn f\n\n\
            "data ℕ : Type 0 where\n  zero : ℕ\n\nrecord Op (A : Type 0) : Type 0 where\n  op : A → A → A\n\n\
            "depth {depth}: {} elaboration / {} kernel steps",
            "each cut at the display's cap for one term",
            "elaboration took {steps} steps; it should not double with each blank"
            "f (p w i) true = false",
            "f",
            "g (".repeat(n),
            "give `U` its level arguments, `U { … }` (all of them, in the order of its level parameters)",
            "give it as `◌▹◌ {n = …}`, with the operator written before its operands (braces cannot stand between an operator's parts), or put the tuple",
            "give it by adding `{n = …}` after the arguments that come before it in `tagL`'s type (not straight after `tagL`), or put the tuple",
            "give it by writing the operator before its operands, `◌⊲◌ …`, and adding `{n = …}` after the operands that come before it in `◌⊲◌`'s type, or put the tuple",
            "give that argument as `◌∙◌ {X = …}`, with the operator written before its operands (braces cannot stand between an operator's parts)",
            "give that argument as `◌⊕◌ {A = …}`, with the operator written before its operands (braces cannot stand between an operator's parts)",
            "give that argument by adding `{B = …}` after the arguments that come before it in `late`'s type (not straight after `late`)",
            "give that argument by adding `{Y = …}` after the arguments that come before it in `.pick`'s type, keeping what is written before `.pick` (not as `Fun.pick {Y = …}`)",
            "give that field by adding `{n = …}` after the arguments that come before it in `tagQ`'s type (not straight after `tagQ`)",
            "give the implicit argument {X} of `Fun.map` in full, by adding `{X = …}` straight after `.map`, keeping what is written before `.map` (not as `Fun.map {X = …}`)",
            "give the implicit field {X} of constructor `packI` in full, by adding `{X = …}` after the arguments that come before it in `packI`'s type (not straight after `packI`)",
            "gone on to compute `even? five 21` and `even? five 20`: the first two calls"
            "H k n h u".into(),
            "h n r w u".into(),
            "hc",
            "i = 0",
            "i = 0",
            "i = 0",
            "i = 0",
            "i = 0",
            "i = 1",
            "i = 1",
            "id ".repeat(d)
            "infixl 1 ◌>>=◌\n◌>>=◌ {ℓ} : {A C : Type ℓ} {v : Wp A} {u : A → Wp C} → Dm A v → ((a : A) → Dm C (u a)) → Dm C",
            "is not yet determined here — it mentions ?0 (a hole); fill that hole first"
            "is not yet determined — it mentions ?ℓ0 (the level argument {ℓ} of `U`); give `U` its level arguments, `U { … }` (all of them, in the order of its level parameters)"
            "k n h u".into(),
            "k n m e r j u".into(),
            "k n m e R u".into(),
            "k n m e r w u".into(),
            "k n m e u".into(),
            "k n m e u".into(),
            "k n m e u".into(),
            "k n m e u".into(),
            "k n m e u".into(),
            "k n m e u".into(),
            "k n m e v R u".into(),
            "k n φ w u",
            "learn s k{k} = when s.f{k} (record s {{ {} = s.{} }}) (record s {{ {} = suc s.f{k} }})\n",
            "left_open" => assert!(d.errors[0].at_a_limit(), "{d:?}"),
            "let y : ℕ = n in at (λ x. P _ x) y u".into(),
            "level",
            "mutual
            "n h u",
            "n m e f u",
            "n m e u",
            "n m h u",
            "n r h u".into(),
            "n r h u".into(),
            "n r s u".into(),
            "n R u",
            "n r u".into(),
            "n r u".into(),
            "n r y R u".into(),
            "n",
            "named"
            "not told"
            "on the face `k = 0` {what} is `{found}`, but the extension (path) type requires `{required}` there"
            "p",
            "p",
            "p",
            "parity",
            "pub record Owes (t r b : ℕ) : Type 0 where\n  pub owes : Id (t + r) b\n\
            "quoted"
            "r e u",
            "r k e u".into(),
            "record M ({names} r : ℕ) : Type 0 where\n  m : Id r r\nabbrev mkM : ({names} r : ℕ) → M {names} r\n\
            "refined",
            "refinedLevel",
            "replace the `_` at 37:23 with the term it stands for",
            "seq d (".repeat(400),
            "seq d (".repeat(400),
            "some 1,330 bytes each",
            "some 370 bytes each",
            "stated",
            "stuck",
            "suc k",
            "suc zero",
            "that text's own type is `Id (pow2 ({large})) (pow2 ({large}))`, each as it stood"
            "twice (".repeat(25),
            "twice : {v : Wp ℕ} → Dm ℕ v → Dm ℕ",
            "twice x = mk _",
            "twice",
            "u{size} : ℕ\nu{size} = two (λ j. let a : ℕ = _ in let h : F a → ℕ = λ k. _ in λ (k : F a). by h k n{size}) (λ y. refl, both n{size})\n"
            "w dn x",
            "w",
            "wrong",
            "x",
            "{above}{}t : ℕ\nt = drop (do\n{}    {}rd{})\n",
            "{arg:?}: {e:?}"
            "{arg:?}: {e:?}"
            "{e:?}"
            "{KERNEL_ONLY_PRE}
            "{KERNEL_ONLY_PRE}{WHERE_PRE}
            "{longer}, {way}: {said}"
            "{name}"
            "{n}: {:?}",
            "{n}: {}",
            "{n}: {}",
            "{n}: {}",
            "{n}: {}",
            "{PAIR_TEST}abbrev pm : Bool → Unit\npm true = {}\npm false = tt\n",
            "{pairs} {power}: {said}"
            "{pairs} {power}: {said}"
            "{prelude}mutual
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
            "{PRE}\nabbrev f : ℕ → ℕ → ℕ\nf n y = h n\n  where\n  g : ℕ → ℕ\n  g zero = y\n  g (suc k) = k\n  h : ℕ → ℕ\n  h zero = y\n  h (suc k) = g (id{written} id k)\n"
            "{PRE}\nabbrev ok : ℕ\nok = id {{0}} {{A = ℕ}} zero\n\nabbrev bad : List ℕ\nbad = id {{0}} {{A = ℕ}} zero\n"
            "{PRE}abbrev T : Type 0\nT = ({} : ℕ) → ℕ\nabbrev t : (f : T) → ℕ\nt f = id (f{})\n",
            "{PRE}data Same {{A : Type 0}} (a : A) : A → Type 0 where
            "{PRE}t : (u : Type 0) (c : Type 0 → Type 0 → Type 0) (z : Type 0) → ℕ\n\
            "{PRE}{NUMBERS_AND_PATHS}abbrev p : Id (pow2 ({large})) (pow2 (suc (suc (suc (suc (suc (ten + five)))))))\np = rfl\n"
            "{PRE}{NUMBERS_AND_PATHS}abbrev wrong : Id (pow2 (ten + ten) + five + 2731) (pow2 (ten + ten) + five + 2730)\nwrong = rfl\n"
            "{PRE}{UNDER_A_BINDER}{}T0 A ⦃x⦄ a = {first}\n{levels}\
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{said}"
            "{steps}: {d:#?}"
            "{steps}: {said}"
            "{text}: {said}"
            "{text}: {}",
            "{what}: {one}"
            "{what}: {said}"
            "λ k s. v (λ a t. u a k t) s",
            "λ k s. v (λ a t. v k t) s",
            "◌>>=◌ m f = mk _",
            "◌>>=◌",
            && !said.contains("gone on to compute"),
            && !said.contains("gone on to compute"),
            && !said.contains("was still open"),
            && said.contains("(`?0`, `?1` in them were still open: write them first, and antt can compare their arguments; if other arguments differ, the mistake may be there)"),
            && said.contains("and the other has `2731` (that text's own)"),
            && said.contains("it stopped while comparing two types"),
            &src,
            &src,
            &src,
            (&[][..], &[][..]),
            (&rows(name)[..], &of(name).notes[..]),
            (d.errors.iter().find(|e| e.kind == EK::BoundaryMismatch)).expect("a boundary refusal");
            (d.errors.iter().find(|e| e.kind == EK::BoundaryMismatch)).expect("a boundary refusal");
            (d.errors.iter().find(|e| e.kind == EK::BoundaryMismatch)).expect("a boundary refusal");
            (d.errors.iter().map(|e| e.message.finding()))
            (d.errors[0].message.finding())
            (d.obligations.iter())
            (d.status, d.obligations, d.errors)
            (get("ok"), get("bad"))
            (get("p"), get("q"))
            )
            )
            )
            )
            )
            )),
            )),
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
            .clone()
            .clone()
            .clone()
            .clone()
            .cloned()
            .cloned()
            .collect();
            .collect();
            .collect();
            .collect();
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .contains("had to wait for a metavariable"),
            .contains("its next missing field takes a `Vec ℕ"),
            .contains("several data types declare it"),
            .decls
            .ends_with("(`_`); replace that `_` with the term it stands for"),
            .expect("declared");
            .expect("dep")
            .expect("e5b")
            .expect("probe")
            .expect("test")
            .expect("test")
            .filter(|d| d.name != "e5" && d.status != Status::Admitted)
            .filter(|part| matches!(part, crate::message::Part::Term(_)))
            .find(|d| d.name == "dep")
            .find(|d| d.name == "e5b")
            .find(|d| d.name == "probe")
            .find(|d| d.name == "test")
            .find(|d| d.name == "test")
            .find(|o| o.origin.describe.contains(whose))
            .find_row(|g| matches!(g.kernel, KernelRef::Sort(_)) && g.name.ends_with(name))
            .finding()
            .finding()
            .finding()
            .first()
            .flat_map(|it| it.solved_late.clone())
            .glued
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .join(" ");
            .map(|(at, _)| &said[at..at + 2])
            .map(|(row, g)| match g.kernel {
            .map(|e| e.message.finding())
            .map(|i| format!("a{i}"))
            .map(|k| {
            .map(|n| c.decls.iter().find(|d| d.name == *n).expect("decl").clone())
            .map(|part| part.print().into_text())
            .map(|row: &[String; 3]| row.each_ref().map(|s| &**s)),
            .match_indices('?')
            .message
            .message
            .message
            .spent
            .starts_with("(i : 𝕀) → [ i = 0 ] →"),
            .steps
            .sum::<u64>()
            .ty
            .unwrap_or_default(),
            .unwrap_or_else(|| panic!("{n}: {:?}", d.obligations));
            ["0", "1"],
            ["b", "suc b"],
            ["dbl (pow2 20) + pow2 20", "dbl ?0 + pow2 20"],
            ["k", "suc k"],
            ["n", "suc n"],
            ["n", "suc n"],
            ["pow2 (2 + 20)", "pow2 (1 + 20)"],
            ["pow2 (ten + ten) + 2730", "pow2 (ten + ten) + 2731"],
            ["pow2 20 + ten", "five + pow2 20"],
            ["pow2 20", "pow2 21"],
            ["pow2 21", "pow2 20"],
            ["suc a", "a"],
            ["suc a", "a"],
            [crate::elab::error::Related::Introduced { at, .. }]
            [crate::elab::error::Related::Introduced { name, at, .. }]
            [mapped.map(|_| ()), vars.map(|_| ())]
            _ => assert!(
            all.join(" ")
            asks.memory.elaboration_peak_charged_bytes
            assert!(
            assert!(
            assert!(
            assert!(asks.errors.is_empty(), "{:?}", asks.errors);
            assert!(d.steps.elaboration < 100_000, "{name}: {:?}", d.steps);
            assert!(d.steps.elaboration < 3_000_000, "{name}: {:?}", d.steps);
            assert!(k == Some(super::KERNELS_KIND), "{n}: {k:?} {m}");
            assert!(k == Some(super::KERNELS_KIND), "{n}: {k:?} {m}");
            assert!(m.contains(super::KERNELS_WORDS), "{n}: {m}");
            assert!(t.steps.elaboration < 20_000, "{first}: {:?}", t.steps);
            assert_eq!(&src[at.start as usize..at.end as usize], "_");
            assert_eq!(d.notes.iter().filter(large).count(), told, "{:#?}", d.notes);
            assert_eq!(d.status, Status::Admitted, "{d:#?}");
            assert_eq!(d.status, Status::Admitted, "{d:#?}");
            assert_eq!(d.status, Status::Admitted, "{d:#?}");
            assert_eq!(d.status, Status::Admitted, "{d:#?}");
            assert_eq!(d.status, Status::Admitted, "{d:#?}");
            assert_eq!(d.status, Status::Admitted, "{d:#?}");
            assert_eq!(d.status, Status::Admitted, "{d:#?}");
            assert_eq!(d.status, Status::Admitted, "{d:#?}");
            assert_eq!(d.status, Status::Admitted, "{d:?}");
            assert_eq!(d.status, Status::Admitted, "{d:?}");
            assert_eq!(d.status, Status::Admitted, "{d:?}");
            assert_eq!(d.status, Status::Admitted, "{d:?}");
            assert_eq!(d.status, Status::Admitted, "{d:?}");
            assert_eq!(d.status, Status::Admitted, "{name}");
            assert_eq!(d.status, Status::Admitted, "{n}: {d:#?}");
            assert_eq!(d.status, Status::Rejected, "{d:?}");
            assert_eq!(d.status, Status::Unsolved, "{d:?}");
            assert_eq!(describe, "`_`");
            assert_eq!(e.kind, EK::TypeMismatch, "{d:#?}");
            assert_eq!(f.status, Status::Admitted, "{f:#?}");
            assert_eq!(other.status, Status::Admitted, "{other:#?}");
            assert_eq!(s, Status::Admitted, "{n}: {m}");
            assert_eq!(s, Status::Admitted, "{n}: {m}");
            assert_eq!(s, Status::Rejected, "{n}: {m}");
            assert_eq!(s, Status::Rejected, "{n}: {m}");
            assert_eq!(t.status, Status::Admitted, "{first}: {t:?}");
            at : {{A : Type 0}} ⦃x : C A⦄ → A → P (T16 A x.c)\nat a = p\n\
            c.decls
            c.decls
            c.decls.into_iter().last().expect("a declaration")
            c.decls.last().expect("t").auxiliary.len(),
            c.normal_form("t"),
            call(2730)
            call(2731),
            calls,
            calls,
            crate::session::check_file_with(
            crate::session::check_file_with(
            crate::session::check_file_with(
            crate::session::check_file_with(
            crate::session::check_file_with(&s, crate::session::CheckOptions::under(limits))
            crate::session::CheckOptions::under(
            crate::session::CheckOptions::under(
            crate::session::CheckOptions::under(
            d.errors[0].kind,
            d.errors[0].message.finding()
            d.errors[0].related
            d.errors[0].sides_are_as_solved()
            d.errors[0].words()
            d.errors[0].words()
            d.errors[0].words()
            d.errors[0].words().contains(said),
            d.errors[0].words().ends_with(ending),
            d.errors[0].words().ends_with(ending),
            d.steps.elaboration
            d.steps.elaboration
            d.steps.elaboration
            d.steps.elaboration
            d.steps.elaboration
            d.steps.elaboration
            d.steps.elaboration
            d.steps.elaboration
            d.steps.elaboration
            d.steps.elaboration < 10_000 && d.steps.kernel < 10_000,
            d.steps.elaboration,
            d.steps.kernel
            dups(n)
            e.kind,
            e.words()
            e.words().contains("on the face `i = "),
            e.words().contains(blank) && e.words().contains(edit),
            each : {{I M : Type 0}} → (I → P M) → I → P M → ℕ\neach h a q = zero\n\
            EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit),
            EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit),
            f(k + 1),
            f(k + 2)
            f(k + 2),
            f.steps.kernel
            first("large solution: `twice` is called 25 times"),
            first("large solution: `◌>>=◌` is called 8 times")
            for _ in 0..depth {
            for d in &c.decls {
            format!("  k x{n} (◌∙◌ {{a = x{n}}} {{b = x{n}}} {{c = x{n}}} (e x{n}) (e x{n}))\n")
            format!("abbrev L{i} : ℕ → ℕ → ℕ → Type 0\nL{i} a x c = {below} a x c\n")
            format!("over : Eq B ({large}) tt → B → B\nover e b = g (h (j b))\n  where\n{helpers}");
            format!("{before}did not finish in N{after}")
            format!("{e} (r : D n) (j : 𝕀) → P (hcom 0 1 r [ j = 0 ↦ _. r ]) n"),
            format!("{e} (R : ℕ → ℕ → ℕ → Type 0) → R (suc k) (after k m) n"),
            format!("{e} (v : Q k) (R : (a : ℕ) → Q a → ℕ → Type 0) → R k v n"),
            format!("{PRE}t : ℕ\nt = {blanks}{}zero\n", links.concat())
            g = format!("dup ({gt}) ({g})");
            g = format!("F ({g})");
            gt = format!("R2 ({gt})");
            head(0)
            i - 1
            i - 1,
            if backward {
            if i == depth {
            it,
            it,
            it,
            it.1.starts_with("large solution: 299 `let`s or binds here state no type")
            it.1.starts_with("large solution: `both` is called 2000 times")
            it.1.starts_with("large solution: `seq` is called 400 times")
            it.into(),
            it.into(),
            it.into(),
            it.into(),
            it.into(),
            it.into(),
            it.into(),
            it.into(),
            it.into(),
            it.into(),
            it.into(),
            it.into(),
            k_hole.errors[0].related.as_slice(),
            k_level.errors[0].related.as_slice(),
            lambdas
            let (at, refls) = (format!("at{order}_{size}"), "refl, ".repeat(order.len()));
            let (s, _, m) = first_error(c, n);
            let (s, _, m) = first_error(c, n);
            let (s, k, m) = first_error(c, n);
            let (s, k, m) = first_error(c, n);
            let (ts, mut todo, mut lambdas) = (c.globals.terms(), vec![body], 0);
            let (two, close) = ("two (".repeat(19), ")".repeat(19));
            let after = after.trim_start_matches(|c: char| c.is_ascii_digit());
            let all: Vec<String> = (0..pairs).map(|i| sum(more(i))).collect();
            let asks = last(text, antt_terms::store::Limits::DEFAULT_MAX_BYTES);
            let below = if i == 1 {
            let blanks = String::from_iter((0..=n).map(|k| format!("let a{k} : Type 1 = _ in ")));
            let c = check_file(&s, antt_terms::StackBudget::UNLIMITED);
            let c = check_file(&src(level_written), antt_terms::StackBudget::UNLIMITED);
            let c = check_file(&src(level_written, 8), antt_terms::StackBudget::UNLIMITED);
            let c = crate::session::check_file_with(&format!("{src}{text}"), options);
            let d = (c.decls.iter().find(|d| d.name == name)).expect("a report");
            let d = c
            let d = c.decls.iter().find(|d| d.name == "t").expect("t");
            let d = c.decls.iter().find(|d| d.name == "t").expect("t");
            let d = c.decls.iter().find(|d| d.name == "t").expect("t");
            let d = c.decls.iter().find(|d| d.name == "t").expect("t");
            let d = c.decls.iter().find(|d| d.name == "test").expect("test");
            let d = c.decls.iter().find(|d| d.name == "uses").expect("uses");
            let d = c.decls.iter().find(|d| d.name == "val").expect("val");
            let d = c.decls.iter().find(|d| d.name == "val").expect("val");
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            let d = c.decls.iter().find(|d| d.name == name).expect("declared");
            let d = c.decls.last().expect("t");
            let d = c.decls.last().expect("t");
            let def = (c.lookup_written(name)).and_then(|d| c.globals.def(d));
            let e = d.errors.first().expect("refused");
            let f = c.decls.iter().find(|d| d.name == "f").expect("f");
            let g = antt_terms::Globals::with_limits(Limits::on(stack));
            let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("decl").clone();
            let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("decl").clone();
            let large = |it: &&(_, String)| it.1.starts_with(crate::report::LARGE_SOLUTION_NOTE);
            let limits = antt_terms::store::Limits::on(stack).with_max_bytes(bytes);
            let limits = antt_terms::store::Limits::on(stack).with_max_steps(20_000);
            let mapped = outside_a_task(stack, |s| {
            let mut links = Vec::from_iter(
            let mut t = ts.add(Tm::Var(Ix(0)));
            let of = |c: char| parts[c as usize - '0' as usize];
            let options = crate::session::CheckOptions::under(limits);
            let s = src(n);
            let Some(antt_terms::globals::DefBody::Checked(body)) = def.map(|it| it.body) else {
            let stack = antt_terms::StackBudget::at_thread_entry(STACK);
            let started = super::OnCpu::start();
            let t = c.decls.last().expect("t");
            let text = format!(
            let took = started.elapsed();
            let ts = g.terms();
            let ty = order.chars().map(of).collect::<Vec<_>>().join(" × ");
            let vars = outside_a_task(stack, |s| map_vars(ts, s, t, 0, &mut |_, _, _| None));
            let x = ts.name("x");
            links.push(format!("let e : Id (Type 1) a{n} (Type 0) = refl in "));
            n == "refined"
            names.join(" "),
            nest("cons zero (", "nil")
            nest("suc (", "zero"),
            None => assert_eq!(status, Status::Admitted, "{name}"),
            None => format!("{} ({})\n{}\n\n", it.1, it.2, it.3),
            None,
            one.len() + other.len() > crate::report::CALLS_WORTH_SHOWING,
            other_side("k"),
            other_side("k"),
            other_side("k"),
            other_side("second (at0 (λ i. e i)) (e 1)"),
            other_side("second n (two_to 30)"),
            panic!(
            said.contains("computed as far as they go, the two values "),
            said.contains("F {?ℓ0} sixteen") && said.contains("the level argument {ℓ} of `mk"),
            said.contains("gone on to compute `pow2 21` and `pow2 20`: the first two calls"),
            said.contains("gone on to compute"),
            said.contains("outgrew the memory limit") && !said.contains("in the check of"),
            said.contains(&format!(
            said.contains(&format!(
            shown,
            shown.then_some(the_mistake),
            Some("lv"),
            Some("◌+◌"),
            Some("◌+◌"),
            Some(["pow2 21".to_string(), "pow2 20".to_string()]),
            Some([ty, body, call]) => format!("{ty}\n{body}\n\n{} ({call})\n{}\n\n", it.1, it.3),
            Some(k) => assert_eq!(status, want, "{:?}", texts[k]),
            src += &format!(
            steps < 300_000,
            String::from_iter((0..8).map(|k| format!("    x{k} ← rd\n"))),
            String::from_iter(rules.iter().enumerate().map(rule)),
            t : ℕ → ℕ\nt n = each (λ j. {call}) n (at n)\n",
            text += &format!(
            text(&|k| format!("lv zero ({}) {k}", sum(133))),
            text(&|k| format!("{} + {k}", sum(133))),
            text(&|k| format!("{} + {k}", sum(37))),
            text(&|k| format!("{} + {k}", sum(480))),
            took
            typed("D (at0 (λ i. e i))"),
            u.origin
            w("Q (second n k)", "Q (second (e 0) k)"),
            way == "not told" || crate::report::keeps_its_end(&said),
            while let Some(t) = todo.pop() {
            |d| format!("two calls of `{d}` that are too long to quote here (antt's JSON report lists them under `unfolded_first`, each cut at 4096 bytes)"),
            || format!("`{one}` and `{other}`"),
            }
            }
            }
            }
            }
            } else {
            } else {
            })
            })
            });
            };
            };
         (n0 : ℕ) (h0 : ℕ → ℕ) (pr : Unit {{0}} → ℕ × ℕ) where
         abbrev b : Big\nb = big ℕ\n\nabbrev f {k} : (T : Type k) → {A : Type k} → A → ℕ\nf T a = zero\n\n\
         abbrev B : ℕ → ℕ → ℕ → Type 0\nB a x c = Id a a → Id x x → Id c c → ℕ\n{layers}\
         abbrev F : ℕ → ℕ → Type 0\nF x n = Id (x + pow2 n) zero → ℕ\n\
         abbrev g : {{F : ℕ → Type 0}} → (F zero → ℕ) → ((n : ℕ) → Id (F n) (T (n + k))) → ℕ\ng h r = zero\n\
         abbrev inferred : (y : ℕ) → L{top} (num y + pow2 k) five (num (pow2 k))\ninferred = lem\n\
         abbrev k : ℕ\nk = pow2 (five + ten)\n\
         abbrev k : ℕ\nk = suc (suc (suc (suc ten)))\n\
         abbrev k0 : T' k → ℕ\nk0 p = zero\n\
         abbrev lem : {{x : ℕ}} → (y : ℕ) → L{top} (num (same y) + pow2 k) x (pow2 k)\nlem = λ y p q r. zero\n\
         abbrev q : ℕ\nq = g k0 (λ n. rfl)\n"
         abbrev same : ℕ → ℕ\nsame n = n\n\
         abbrev T' : ℕ → Type 0\nT' zero = ℕ\nT' (suc n) = ℕ → T' n\n\
         abbrev uses : ℕ\nuses = f ℕ b\n",
         abbrev written : (y : ℕ) → L{top} (num y + pow2 k) five (num (pow2 k))\nwritten = lem {{x = five}}\n"
         chain : {{f0 f1 f2 f3 : T → T}} → {} → {} → {} → ((x : T) → Eq T (f0 x) (tcoe 0 1 (i. X {tts}) x)) → B\n\
         chain e0 e1 e2 e3 = tt\n\nk : {{A : Type 0}} → A → B → B\nk a b = b\n\n",
         data Box (t : F five k → ℕ) : Type 0 where\n\
         data Box (t : T) : Type 0 where\n  box : Box t\n\
         data Eq (A : Type 0) (a : A) : A → Type 0 where\n  rf : Eq A a a\n\nabbrev T : Type 0\nT = X {tts}zero\n\n\
         data X ({ps}: B) : N → Type 0 where\n  mk : X {ps}zero\n\n\
         holed : F five k → ℕ × ℕ\nholed f = (lem f, ?)\n\
         inferred : F five k → ℕ\ninferred f = lem f\n\
         instance abbrev it : {{x : ℕ}} → C (F x k)\nit = record {{ v = zero }}\n\
         lem : {{x : ℕ}} → F x k → ℕ\nlem f = zero\n\
         mod _ (b : Box lem) (c : let A = ℕ in A) where\n{inside}",
         mod _ (c : Box (λ f. lem f)) where\n  inside : ℕ\n  inside = zero\n\
         need : ⦃c : C (F five k)⦄ → ℕ\nneed = zero\nfound : ℕ\nfound = need\n"
         nx : {{n : ℕ}} → Ok n → Ok (suc n)\nnx o = ok\n\nt : ℕ → Ok zero → ℕ\nt zero o0 = zero\nt (suc m) o0 =\n{lets}  m\n"
         record C (A : Type 0) : Type 0 where\n  v : ℕ\n\
         t : (G : Type 0 → Type 0) → {} → ℕ\nt G f = let H : Type 0 → Type 0 = _ in let g : {} = f in zero\n",
         written : F five k → ℕ\nwritten f = lem {{x = five}} f\n\
        !d.obligations.is_empty(),
        !said.contains("gone on to compute") && e.unfolded_first().is_none(),
        "  cT (leaf n) = ign (λ i. [ i = 0 ↦ true ]) n where
        "  cT (leaf n) = ign (λ i. [ i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. vin j a (honest (e.0 a) b)) true ]) n where
        "  cT (leaf n) = n where
        "  cT (leaf n) = pick (box n) (ign (λ i. [ i = 0 ↦ true ]) n) where
        "  cT (leaf n) = pick (box n) (ign (λ i. [ i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. vin j a (honest (e.0 a) b)) true ]) n) where
        "  cT (leaf n) = two n where
        ")".repeat(400)
        ")".repeat(depth)
        "../../../../fixtures/surface/accept/clauses/ALongBlankOfARecursiveCallIsNotDecidedByTheFirstAttemptsHypothesis.antt"
        "[needs a calm machine] {n} arguments took {small:?} but {large_n} took {large:?} — more than 10×, so not linear"
        "\
        "\
        "\
        "a forced pruning is still made: {d:?}"
        "abbrev p : Id (pow2 20 + five) (five + pow2 20)\np = rfl\n",
        "abbrev T : ((j : 𝕀) → Type 0 [ j = 0 ↦ ℕ | j = 1 ↦ (ℕ → ℕ) ]) → Di false → Type 0
        "abbrev T : ((j : 𝕀) → Type 0 [ j = 0 ↦ ℕ | j = 1 ↦ (ℕ → ℕ) ]) → Susp → Type 0
        "abbrev T : ((j : 𝕀) → Type 0 [ j = 0 ↦ ℕ | j = 1 ↦ ℕ ]) → Di false → Type 0
        "abbrev T : ℕ → Type 0
        "abbrev T : ℕ → Type 0
        "data B : Type 0 where\n  tt ff : B\n\ndata N : Type 0 where\n  zero : N\n  suc : N → N\n\n\
        "data Di : Bool → Type 0 where
        "data W : ℕ → Type 0 where
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Ok (n : ℕ) : Type 0 where\n  ok : Ok n\n\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n\ndata Big : Type 1 where\n  big : Type 0 → Big\n\n\
        "E5 surface: status = {:?}; errors = {:?}; obligations = {:?}",
        "E5b surface (no shared head): status = {:?}; errors = {:?}; obligations = {:?}",
        "elaboration steps at nesting 8: level written {written}, inferred {inferred}"
        "elaboration steps {}",
        "elaboration steps: level written {written}, inferred {inferred}"
        "elaboration {elab} / kernel {kernel} steps: the solution was recorded computed"
        "f (".repeat(depth),
        "from Rule use ℕ, Fn, seq, drop\n\nt : (h : ℕ → ℕ) → Fn h → ℕ\nt h d = drop ({}d{})\n",
        "g2 (suc (N y)) (g (f (N y)))",
        "gG (λ h. h (N y))",
        "Id (ℕ → G zero) e (λ j. mkG (z j)) → Id (ℕ → F zero) h (λ j. mkF) → M",
        "Id ℕ (z j).c (z j).c × Id (G zero) (e j) (mkG i)",
        "idTest is not linear: depth 24 {} steps, depth 40 {}",
        "k x0 (e x0 ∙ e x0)",
        "okField",
        "okFirst",
        "okFirst",
        "okLate",
        "okLate",
        "okLateField",
        "okLateOp",
        "okMentioned",
        "okOp",
        "okOp",
        "okOpened",
        "okOpenedOp",
        "okPart",
        "okRenamed",
        "p",
        "plus (h0 (suc (N y))) zero",
        "plus n0 (suc (N y))",
        "seq d (".repeat(400),
        "solved late: writing the implicit argument {x} of `lem`, as `lem {x = …}`, may speed";
        "the placeholder is reported undetermined: {d:?}"
        "the setup declarations are admitted: {pre:?}"
        "the universe mismatch is the ELABORATOR's, at the obligation — {:?}",
        "tt ".repeat(256),
        "{bad:?}"
        "{c11:?}"
        "{c12:?}"
        "{d:?}"
        "{d:?}"
        "{e:?}"
        "{e:?}"
        "{e:?}"
        "{e:?}"
        "{e:?}"
        "{ends:?}"
        "{good:?}"
        "{inferred} against {written}"
        "{k:?}"
        "{k:?}"
        "{k_hole:?}"
        "{k_hole:?}"
        "{k_level:?}"
        "{k_level:?}"
        "{KERNEL_ONLY_PRE}{WHERE_PRE}
        "{KERNEL_ONLY_PRE}{WHERE_PRE}
        "{KERNEL_ONLY_PRE}{WHERE_PRE}
        "{left} and {right} steps against {written}"
        "{notes:#?}"
        "{once:?} {twice:?}"
        "{p3:?}"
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
        "{pre}
        "{pre}
        "{pre}
        "{pre}
        "{pre}
        "{PRE}\
        "{PRE}\
        "{PRE}\
        "{PRE}\
        "{PRE}data Box (s t : ℕ → ℕ) (p q : ℕ) : Type 0 where
        "{PRE}data T2 (A C : Type 0) : Type 0 where\n  t2 : T2 A C\n\n\
        "{PRE}data Tag : ℕ → Type 0 where
        "{PRE}{BESIDE_A_REPEATED_VARIABLE}\
        "{PRE}{BESIDE_A_REPEATED_VARIABLE}\
        "{PRE}{BESIDE_A_REPEATED_VARIABLE}\
        "{PRE}{BESIDE_A_REPEATED_VARIABLE}\
        "{PRE}{NUMBERS_AND_PATHS}abbrev k : ℕ\nk = suc (suc (suc (suc ten)))\n\
        "{PRE}{NUMBERS_AND_PATHS}abbrev num : ℕ → ℕ\nnum zero = zero\nnum (suc n) = suc (num n)\n\
        "{PRE}{NUMBERS_AND_PATHS}abbrev p : Id (pow2 20 + five) (five + pow2 20)\np = rfl\n"
        "{PRE}{NUMBERS_AND_PATHS}abbrev T : ℕ → Type 0\nT zero = ℕ\nT (suc n) = ℕ → T n\n\
        "{PRE}{UNDER_A_BINDER}\
        "{PRE}{UNDER_A_BINDER}\
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{told:?}"
        "{use0:?}"
        "{}",
        "{}",
        "{}abbrev T : Type 0\nT = (y : ℕ) → L{top} (num y + pow2 k) five (num (pow2 k))\n\
        &format!(
        &format!(
        &format!(
        &format!(
        &format!(
        &format!("k {tree} (e {tree} ∙ e {tree})"),
        &format!("{PRE}\nabbrev k : ℕ → ℕ → ℕ\nk x y = const x y\n"),
        &format!("{PRE}\nabbrev p : ℕ\np = id {{0}} {{A = _}} zero\n\nabbrev q : ℕ\nq = _ zero\n"),
        &format!("{PRE}\nabbrev s : List _\ns = nil {{A = ℕ}}\n"),
        &format!("{PRE}\nabbrev two : ℕ\ntwo = id (suc zero)\n"),
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("a-generalized-argument", a_generalized_argument),
        ("a-sibling-call", a_sibling_call),
        ("alone", alone),
        ("atFirst", "give it as `tagF {n = …}`, or put the tuple"),
        ("atFirst", "give that argument as `first {B = …}`"),
        ("atOpened", "give that argument as `unit {X = …}`"),
        ("atOpPrefix", "give that argument as `◌⊕◌ {A = …}`"),
        ("atPlain", "give that argument as `ap_plain {B = …}`"),
        ("atRenamedPrefix", "give that argument as `mul {X = …}`"),
        ("beside a dependent implicit", beside_a_dependent_implicit),
        ("beside-a-let", beside_a_let),
        ("by-clause", "this clause's body", "n", "back n (rfl n) i"),
        ("by-function", "this λ's body", "m", "suc m"),
        ("by-lambda", "this λ's body", "n", "back n (rfl n) i"),
        ("Id A x.c a", "at j"),
        ("Id ℕ (g (f x)) zero × Id (C A) x x", "at {A = ℕ} ⦃x = _⦄ j"),
        ("ignored argument", ignored),
        ("in a later function", in_a_later_function),
        ("no-call", no_call),
        ("openField", "{X} of `Fun.map`", "….map {X = ▢}"),
        ("openLate", "{B} of `late`", "late … {B = ▢}"),
        ("openLateField", "{Y} of `Fun.pick`", "….pick … {Y = ▢}"),
        ("owedField", "{X} of `Fun.map`", "….map {X = ▢}"),
        ("owedFirst", "{B} of `first`", "first {B = ▢}"),
        ("owedLate", "{B} of `late`", "late … {B = ▢}"),
        ("owedLateField", "{Y} of `Fun.pick`", "….pick … {Y = ▢}"),
        ("owedOp", "{A} of `◌⊕◌`", "◌⊕◌ {A = ▢}"),
        ("owedOpened", "{X} of `unit`", "unit {X = ▢}"),
        ("owedOpenedOp", "{X} of `◌∙◌`", "◌∙◌ {X = ▢}"),
        ("owedOpPrefix", "{A} of `◌⊕◌`", "◌⊕◌ {A = ▢}"),
        ("owedPlain", "{B} of `ap_plain`", "ap_plain {B = ▢}"),
        ("owedRenamed", "{X} of `one`", "one {X = ▢}"),
        ("owedRenamedOp", "{X} of `◌⋆◌`", "◌⋆◌ {X = ▢}"),
        ("owedSection", "{X} of `◌⋆◌`", "◌⋆◌ {X = ▢}"),
        ("the implicit argument {x} of `lem`", call, noted_at)
        ("under-a-proof", under_a_proof),
        ("unused function", unused),
        (&**what, at.start as usize, at),
        (&rows("inferred")[..], &of("inferred").notes[..])
        (bad, d)
        (bad.errors[0].message.finding()).contains("`{n = …}` names no implicit field here"),
        (d.status, d.errors.len())
        (d.status, d.errors.len())
        (d.status, d.steps.elaboration, d.steps.kernel)
        (decls.iter().find(|d| d.name == n)).unwrap_or_else(|| {
        (format!("t o0 = do\n{binds}  ret zero\n"), true),
        (format!("t o0 = ret zero{apart}\n"), false),
        (get("bad"), get("good"))
        (get("ends"), get("line"))
        (get("kLevel"), get("kHole"))
        (get("len"), get("k"))
        (get("p1"), get("p2"))
        (get("use0"), get("U"))
        (get("waited"), get("direct"))
        (k_hole.errors[0].words()).ends_with(
        (k_level.errors[0].words()).ends_with(
        (of("once"), of("left"), of("written"))
        (steps(true), steps(false))
        (steps(true), steps(false))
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
        ) && !said.contains("a lemma can say so"),
        ) && said.contains("a lemma can say so")
        )),
        )),
        )),
        )),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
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
        .collect();
        .collect();
        .collect();
        .collect();
        .decls
        .filter(|part| matches!(part, crate::message::Part::Term(_)))
        .find(|d| d.name == name)
        .find(|o| o.origin.describe.contains("{n} of constructor `tagF`"))
        .find(|o| o.origin.describe.contains("{n} of constructor `tagL`"))
        .find(|o| o.origin.describe.contains("{X} of constructor `packL`"))
        .find(|u| {
        .iter()
        .iter()
        .map(|i| {
        .map(|i| {
        .map(|n| format!("  let w{n} : ℕ = w{m} + w{m} in\n", m = n - 1))
        .map(|part| part.print().into_text())
        .obligations
        .rev()
        .unwrap_or_else(|| panic!("{:?}", first.obligations));
        .unwrap_or_else(|| panic!("{:?}", open.obligations));
        .unwrap_or_else(|| panic!("{:?}", owed.obligations));
        .unwrap_or_else(|| panic!("{d:?}"));
        .unwrap_or_else(|| panic!("{name} is declared"));
        // (`r` comes out of the type of `y`, which is repeated in the first of these rows and no argument of the blank in the second)
        // (`vk`, `lk`: the annotation mentions nothing open, but its variable's type (`vk`), or the
        // (a quoted span of over 1,224 bytes loses its middle)
        // (a text that includes KERNEL_ONLY_PRE tests what only the kernel refuses, so the door lies)
        // (an opened field goes by the name that it has at the place)
        // (four times 2 MiB, and those 2 MiB)
        // (no two calls are shown: the comparisons of those whose attempts fail here, inside the computing of `k`, all come back)
        // (the first occurrence keeps a binder whose type names `j`, and the last drops it)
        // (the fourth is the type at which the two are compared)
        // (the ill-typed twin is refused by the comparison that waited, not by the kernel too early)
        // (the steps go to `k0`'s argument, whose place the refusal tells)
        // (to compute the type of `h` would take 2 ^ 30 steps, and the other side's normal form does not use `h`)
        // a blank under a function that looks at it: not `dbl (pow2 20)` and `dbl ?0`, which the kernel finds different at once, but the
        // final; `ck`, `ck'`: a chain of solutions 22 deep stays glued in the question)
        // it stands beside two blanks that are still open, so that nothing is said of where the two types differ
        // level its own level metavariable was solved to (`lk`), still is: a refusal then is not
        // not the two calls of `id`, which has three arguments on one side and two on the other: none was compared
        // not the two types over again, `P 1` and `P 2`, on which the first attempt fails; and in a declaration with no blank at all,
        // the difference lies under a definition, which the two types show by its name
        // two calls around them, into which the steps go
        // two sums that differ in a numeral
        // whose comparisons are otherwise the kernel's own
        400_000,
        500_000,
        500_000,
        <[String; 3]>::try_from(quoted).expect("three texts")
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        [
        ["(k n : ℕ) → Q k", "k n u", "at _ n u"],
        ["(k n : ℕ) → Q k", "k n u", "at_a_family _ n u"],
        ["(k n : ℕ) → Q k", "k n u", "on_a_line _ n (λ i. u)"],
        ["(k n : ℕ) → Q k", "k n u", "on_a_loop (λ x. _) n (λ e. u)"],
        ["(k n : ℕ) → Q k", "k n u", "on_a_loop _ n (λ e. u)"],
        ["(k n i : ℕ) → Q k", "k n i u", "both ℕ _ n i u"],
        ["(k n m : ℕ) → Path ℕ n m → Q k", "k n m e u", "at _ n u"],
        ["(n : ℕ) (R : ℕ → Type 0) → R n", "n R u", "at _ n u"],
        ["(n : ℕ) → Q n", "n u", "at _ n u"],
        ["(n m : ℕ) → Path ℕ n m → P n n", "n m e u", it],
        ["(n r : ℕ) → P r n".into(), "n r u".into(), it.to_string()],
        ["field", "whole"].map(|name| {
        ["overline", "holed", "pth", "pc"]
        ["written", "left", "right"].map(|name| {
        [&on_faces, "n m e j g u", "at (λ x. P (g (e j)) x) n u"],
        [&on_faces, "n m e j g u", it],
        [&on_faces, "n m e j g u", on_a_face],
        [&subtype, "n j g h u", it],
        [by_e, "n m e u", "at (λ x. P n x) n u"],
        [by_e, "n m e u", "at (λ x. P x x) n u"],
        [by_e, "n m e u", it],
        [crate::elab::error::Related::Introduced { describe, at, .. }] => {
        [other_side("k"), "k n m e u".into(), typed("D n")],
        [other_side("k"), "k n m e u".into(), typed("D x")],
        [other_side("k"), "k n m e u".into(), typed("ℕ")],
        [other_side("second n k"), "k n m e u".into(), it.into()],
        [Some(0), Some(1)],
        [w("Q (e 1)", "Q m"), "k n m e r w u".into(), it.into()],
        [w("Q k", "Q k"), "k n m e r w u".into(), it.into()],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        a_blank_handed_down_between_two_numbers()
        abbrev add : ℕ → ℕ → ℕ\nadd zero m = m\nadd (suc n) m = suc (add n m)\n\
        abbrev after : ℕ → List Move → St\nafter c nil = record {{ seed = c{} }}\nafter c (cons m ms) = learn (after c ms) m.kind\n\
        abbrev All : ℕ → List Move → Type 0\nAll c nil = One\n\
        abbrev big : List ℕ → ℕ\nbig l = loop (end l) {n26}\n\
        abbrev both : (n : ℕ) → Both n (λ y. zero) (Id ℕ zero zero)\nboth zero = refl\nboth (suc n) = (λ y. refl, both n)\n\
        abbrev Both : ℕ → (F zero → ℕ) → Type 0 → Type 0\nBoth zero h A = A\nBoth (suc n) h A = ((y : F zero) → Id ℕ (h y) (h y)) × Both n h A\n\
        abbrev dear : ℕ → ℕ\ndear zero = after (two_to 30) zero\ndear (suc n) = n\n\
        abbrev end : List ℕ → ℕ\nend nil = zero\nend (cons _ xs) = end xs\n\
        abbrev fib : ℕ → ℕ\nfib zero = zero\nfib (suc zero) = suc zero\nfib (suc (suc n)) = add (fib n) (fib (suc n))\n\
        abbrev H : ℕ → List ℕ → Type 0\nH c nil = spin (fib (add c {n25}))\nH c (cons _ xs) = ℕ × H c xs\n\
        abbrev Ig : {{A : Type 0}} → A → Type 0\nIg a = ℕ\n\
        abbrev learn : St → Kind → St\n{}\
        abbrev len : List ℕ → ℕ\nlen nil = zero\nlen (cons _ xs) = suc (len xs)\n\
        abbrev loop : ℕ → ℕ → ℕ\nloop k zero = k\nloop k (suc n) = loop (loop k n) n\n\
        abbrev P : List ℕ → Type 0\nP l = Same (len l) zero × R {n12} l\n\
        abbrev P : List ℕ → ℕ → Type 0\nP l m = Same (end l) m × Same (size l) m\n\
        abbrev pad : (n : ℕ) → Pad n i\npad zero = zero\npad (suc n) = λ a. pad n\n\
        abbrev Pad : ℕ → C ℕ → Type 0\nPad zero x = ℕ\nPad (suc n) x = ℕ → Pad n x\n\
        abbrev Q : List ℕ → ℕ → Type 0\nQ l m = Same (end l) m × Same (size l) m × Same (big l) m\n\
        abbrev R : ℕ → List ℕ → Type 0\nR zero l = H zero l\nR (suc n) l = R n l × R n l\n\
        abbrev size : List ℕ → ℕ\nsize nil = spin ({many} zero)\nsize (cons _ xs) = suc (size xs)\n\
        abbrev spin : ℕ → Type 0\nspin zero = ℕ\nspin (suc n) = spin n\n\
        abbrev spin : ℕ → ℕ\nspin zero = zero\nspin (suc n) = spin n\n\
        abbrev t : (e : ℕ → List ℕ) → P (pick e) → R e → ℕ\nt e p r = blank p r\n\n\
        abbrev tell : St → Kind → ℕ\n{}\
        abbrev twice : (ℕ → ℕ) → ℕ → ℕ\ntwice f n = f (f n)\n\
        abbrev u : (A : Type 0) ⦃e : (a : A) → Is A a⦄ → P (λ a. pick (λ _. (e a).v) zero) → ℕ\nu A p = looked_up p\n";
        abbrev when : {{A : Type 0}} → ℕ → A → A → A\nwhen zero a b = a\nwhen (suc _) a b = b\n\
        All c (cons m ms) = Same m.said (tell (learn (after c ms) m.kind) m.kind) × All c ms\n\
        antt_terms::with_large_stack(move |_| check_file(src, antt_terms::StackBudget::UNLIMITED));
        antt_terms::with_large_stack(move |_| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        apart : (xs : List ℕ) (m : ℕ) → P xs m → Same (big xs) m → ℕ\napart xs m a b = of_two _ m a b\n\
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
        assert!(!notes.contains("internal:"), "{steps}: {notes}");
        assert!(!said.contains("gone on to compute"), "{steps}: {said}");
        assert!(!said.contains("In plain terms"), "{text}: {said}");
        assert!(!said.contains("is admitted"), "{text}: {said}");
        assert!(crate::report::keeps_its_end(&said), "{what}: {said}");
        assert!(d.errors.is_empty() && d.obligations.is_empty(), "{d:?}");
        assert!(d.errors[0].words().contains(face), "{d:?}");
        assert!(d.notes.is_empty(), "{:#?}", d.notes);
        assert!(d.steps.elaboration + d.steps.kernel < 500, "{:?}", d.steps);
        assert!(d.steps.elaboration < 100_000, "{:?}", d.steps);
        assert!(free.errors.is_empty(), "{:?}", free.errors);
        assert!(free.memory.elaboration_peak_charged_bytes >> 23 != 0);
        assert!(k == Some(super::KERNELS_KIND), "{what}: {k:?} {m}");
        assert!(kept - small >= 10 << 20, "{kept} {small}");
        assert!(m.contains("had to wait for a metavariable"), "{m}");
        assert!(m.contains(super::KERNELS_WORDS), "{what}: {m}");
        assert!(over.errors.is_empty(), "{:?}", over.errors);
        assert!(said.contains(&wanted), "{name}: {said}");
        assert!(said.contains(holds), "{text}: {said}");
        assert!(said.contains(super::KERNELS_WORDS), "{said}");
        assert!(said.starts_with("compared part by part"), "{said}");
        assert!(said.starts_with("the numeral `0` takes"), "{said}");
        assert!(steps < 5_000, "{steps}");
        assert!(told || d.notes.is_empty(), "{d:#?}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(&src[e.span.start as usize..e.span.end as usize], at, "{name}: {e:?}");
        assert_eq!(argument, 3, "{name}");
        assert_eq!(at, "zero", "{d:?}");
        assert_eq!(at, body, "{d:?}");
        assert_eq!(c.decls.last().expect("t").status, Status::Admitted)
        assert_eq!(calls, Some([one.to_string(), other.to_string()]), "{said}");
        assert_eq!(cut, what.starts_with("each cut"), "{what}: {one}");
        assert_eq!(d.errors[0].kind, EK::BoundaryMismatch, "{d:?}");
        assert_eq!(d.errors[0].kind, EK::BoundaryMismatch, "{d:?}");
        assert_eq!(d.errors[0].kind, EK::BoundaryMismatch, "{d:?}");
        assert_eq!(d.errors[0].kind, EK::CannotInfer, "{d:?}");
        assert_eq!(d.errors[0].kind, EK::CannotInfer, "{d:?}");
        assert_eq!(d.notes.iter().any(chain), told, "{d:#?}");
        assert_eq!(d.notes.iter().filter(named).count(), told, "{:#?}", d.notes);
        assert_eq!(d.notes.iter().filter(named).count(), told, "{:#?}", d.notes);
        assert_eq!(d.status, Status::Admitted, "depth {depth}: {d:#?}");
        assert_eq!(d.status, Status::Admitted, "{a} / {b}: {d:?}");
        assert_eq!(d.status, Status::Admitted, "{d:#?}");
        assert_eq!(d.status, Status::Admitted, "{d:#?}");
        assert_eq!(d.status, Status::Admitted, "{d:#?}");
        assert_eq!(d.status, Status::Admitted, "{d:#?}");
        assert_eq!(d.status, Status::Admitted, "{d:#?}");
        assert_eq!(d.status, Status::Admitted, "{d:#?}");
        assert_eq!(d.status, Status::Admitted, "{d:?}");
        assert_eq!(d.status, Status::Admitted, "{d:?}");
        assert_eq!(d.status, Status::Admitted, "{d:?}");
        assert_eq!(d.status, Status::Admitted, "{hole}: {d:?}");
        assert_eq!(d.status, Status::Admitted, "{n}: {:?}", d.errors);
        assert_eq!(d.status, Status::Admitted, "{n}: {:?}", d.errors);
        assert_eq!(d.status, Status::Admitted, "{wrap}: {d:?}");
        assert_eq!(d.status, Status::Rejected);
        assert_eq!(d.status, Status::Rejected, "{arg:?}: {d:#?}");
        assert_eq!(d.status, Status::Rejected, "{d:?}");
        assert_eq!(d.status, Status::Rejected, "{d:?}");
        assert_eq!(d.status, Status::Rejected, "{n}");
        assert_eq!(d.status, Status::Rejected, "{n}: {d:?}");
        assert_eq!(d.status, Status::Rejected, "{steps}: {d:#?}");
        assert_eq!(d.status, Status::Unsolved, "{d:?}");
        assert_eq!(d.status, Status::Unsolved, "{n}: {:?}", d.errors);
        assert_eq!(e.kind, antt_terms::ErrorKind::ResourceLimit);
        assert_eq!(e.kind, EK::CannotInfer, "{e:?}");
        assert_eq!(e.kind, super::KERNELS_KIND, "{said}");
        assert_eq!(e.limit, Some(antt_terms::store::Resource::Stack));
        assert_eq!(kinds, [EK::BoundaryMismatch], "{text}: {:?}", d.errors);
        assert_eq!(listed.len(), 4, "{text}");
        assert_eq!(listed[..3], [face, sides[0], sides[1]], "{text}");
        assert_eq!(numbers.len(), 1, "{said}");
        assert_eq!(o.decided_by[0].edit, edit, "{n}");
        assert_eq!(of(name).status, Status::Admitted, "{name}");
        assert_eq!(recorder.rows_looked_at(), [row], "{name}");
        assert_eq!(s, Status::Admitted, "{m}");
        assert_eq!(s, Status::Rejected, "{m}");
        assert_eq!(s, Status::Rejected, "{what}: {m}");
        assert_eq!(seen.derived_read(sort).is_some(), has_one, "{name}");
        axiom at_x : (f : ℕ → ℕ) (x : ℕ) → P (f x) x → Q (dear (f x)) → ℕ\n\
        axiom at_z : (f : ℕ → ℕ) (x : ℕ) → P (f x) x → ((z : ℕ) → Q (double (f z))) → ℕ\n\
        axiom both : {{M : Type 0}} (e : ℕ → F zero) → ((j : ℕ) → Id (Type 0) M (Id ℕ (isF (e j)) (isF (e j)) × {} × Id (F zero) (e j) mkF)) → Id (F zero) (e zero) mkF → ℕ\n\
        axiom of : (c : ℕ) (ms : List Move) (m : Move) → All c (cons m ms) → ℕ\n\
        axiom of : {{l : List ℕ}} → P l → ℕ\n\
        axiom of_one : (l : List ℕ) (m : ℕ) → Q l m → ℕ\n\
        axiom of_two : (l : List ℕ) (m : ℕ) → P l m → Same (big l) m → ℕ\n\
        bad.errors[0]
        bad.errors[0].kind,
        bad.errors[0].message.finding()
        bad.errors[0].message.finding().contains("0 field(s)"),
        behind : Id (G zero) (mkG i) (mkG i)\nbehind = (get {h} (λ j. _) {e} (λ j. refl) refl refl).2\n\
        blank : {d : ℕ → List ℕ} → P (pick d) → R d → ℕ\nblank p r = zero\n\n\
        by : (h : F zero → ℕ) (k : F zero) (n : ℕ) → P (Both (suc n) h (Id ℕ (h k) zero))\nby h k n = p\n\
        by_clauses : (c : ℕ) (ms : List Move) (m : Move) → All c (cons m ms) → ℕ\n\
        by_clauses zero ms m h = zero\nby_clauses (suc c) ms m h = of _ _ m h\n",
        c.decls
        c.decls
        c.decls
        c.decls
        c.decls
        c11.errors[0]
        c12.errors[0]
        chained_lets(n, true).replace(&format!("{{a = x{n}}}"), "{a = _}")
        crate::session::check_file_with(
        crate::session::check_file_with(
        crate::session::check_file_with(
        crate::session::check_file_with(&s, crate::session::CheckOptions::under(limits))
        d X F z = let m : Type 1 → Type 1 = _ in let k : m z → m z = λ a. a in \
        d.errors
        d.errors.first().map(|e| e.kind.clone()),
        d.errors.first().map(|e| e.kind.clone()),
        d.obligations[0]
        d.status,
        d.status,
        d.status, d.errors, d.obligations
        d.status, d.errors, d.obligations
        d.steps.elaboration
        d.steps.elaboration
        d.steps.elaboration + d.steps.kernel
        d.steps.elaboration < 100_000,
        data At (t : Tree) : Type 0 where\n\
        data Dm {ℓ} (A : Type ℓ) : Wp A → Type (ℓ + 1) where\n  mk : (v : Wp A) → Dm A v\n\n\
        data F (n : ℕ) : Type 0 where\n  mk : F n\n\
        data F (n : ℕ) : Type 0 where\n  mkF : F n\ndata G (n : ℕ) : Type 0 where\n  mkG : C ℕ → G n\n\
        data I : Type 0 where\n  b : I\n  l : (i : 𝕀) → I [ i = 1 ↦ b ]\n\
        data Kind : Type 0 where\n{}\
        data M (A : Type 0) : Type 0 where\n  ret : A → M A\n\n\
        data Same (a : ℕ) : ℕ → Type 0 where\n  same : Same a a\n\
        data Same (a : ℕ) : ℕ → Type 0 where\n  same : Same a a\n\
        data Same (a : ℕ) : ℕ → Type 0 where\n  same : Same a a\n\
        data Tree : Type 0 where\n  leaf : ℕ → Tree\n  node : Tree → Tree → Tree\n\
        data V : ℕ → Type 0 where\n  more : {{n : ℕ}} → V n → V (suc n)\n\
        deep("G", "ℕ"),
        deep("H", "List ℕ")
        e.kind,
        e.kind,
        e.kind,
        e.kind,
        e.kind,
        e.message.finding().ends_with("what is written computes to `n`, and there it must be `suc n` (both taken with this match's index equations proved by `refl`)"),
        e.words()
        each(&|k| format!(
        each(&|k| format!("  f{k} : ℕ\n")),
        each(&|k| format!("  k{k} : Kind\n")),
        each(&|k| format!("; f{k} = zero")),
        each(&|k| format!("tell s k{k} = when s.f{k} s.{} s.seed\n", f(k + 3))),
        EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit),
        EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit),
        EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit),
        EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit),
        EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit),
        EK::TypeMismatch,
        elab < 200 && kernel < 200,
        ends.errors.is_empty() && ends.obligations.is_empty(),
        f : ℕ → Ig (the (Q (H (after (two_to 30) n))) (v n))\n    f zero = zero\n    f (suc a) = g n a\n    \
        f(&check_file(&src, stack))
        false => format!("  k x{n} (e x{n} ∙ e x{n})\n"),
        fF : {{n : ℕ}} → F n → Unit {{0}}\nfF x = tt\nabbrev isF : F zero → ℕ\nisF mkF = zero\n{}{}\
        first : (h : ℕ → ℕ) (n : ℕ) → P (h (after (two_to 30) n)) n → ((z : ℕ) → Q (double (h (after (two_to 30) z)))) → ℕ\n\
        first h n u v = at_z (λ x. _) n u v\n\
        for _ in 0..24 {
        for _ in 0..depth {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for e in &d.errors {
        for i in 1..=n {
        for n in ["ok", "dk", "dpk", "dck", "dlk", "vk", "lk", "ck", "ck'"] {
        for n in ["s4", "s5", "t5", "g1"] {
        for n in ["st", "sf"] {
        for n in ["t", "c", "w", "u", "d", "dp", "dc", "dl", "dv"] {
        for name in ["apart", "within"] {
        for name in ["first", "last"] {
        for name in ["plain", "in_a_form", "by_clauses"] {
        for order in ["012", "021", "102", "120", "201", "210"] {
        for other in c.decls.iter().filter(|d| d.name != "t") {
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
        format!("{:?}", top.decls.last().expect("t").notes)
        format!("{}{end}{}", each.repeat(600), ")".repeat(600))
        g : (z : ℕ) → ℕ → Ig (the (Q (H (after (two_to 30) z))) (v z))\n    g z zero = zero\n    g z (suc a) = f a\n"
        get("get", ""),
        get("get3", "Id ℕ (isF (h j)) (isF (h j)) × "),
        good.errors.is_empty() && good.obligations.is_empty(),
        grows_less_than(16, [15, 60], Status::Admitted, |n| {
        h a (more {{n = m}} t) (l i) = (λ _. m, (h m t b).1)\n"
        h a (more {{n = m}} t) b = let g : ℕ → ℕ = _ in (g, (h (g _) t b).1)\n    \
        helper : ℕ\nhelper = loc zero\n  where\n    loc : ℕ → ℕ\n    loc o = both {h} (λ j. refl) refl\n",
        in_a_form : (c : ℕ) (ms : List Move) (m : Move) → All c (cons m ms) → ℕ\n\
        in_a_form c ms m h = elim (of _ _ m h) [ | zero ↦ c | suc n ↦ n ]\n\
        include_str!(
        include_str!(
        include_str!(
        include_str!(
        include_str!(
        include_str!(
        inferred < written + written / 4,
        inferred <= written + 30,
        inferred <= written + 30,
        infixl 1 ◌>>=◌\n◌>>=◌ : {A B : Type 0} → M A → (A → M B) → M B\n◌>>=◌ (ret a) f = f a\n\n\
        it.1.starts_with("large solution: 299 `let`s here state no type")
        k.errors[0].message.finding().contains("not yet determined"),
        large < small * 10,
        last : (k n : ℕ) → P k n → Q (dear k) → ℕ\nlast k n u v = at_x (λ x. _) n u v\n"
        later : Id (G zero) (mkG i) (mkG i)\nlater = (get3 {h} (λ j. _) {e} (λ j. refl) refl refl).3\n\
        left.max(right) < 3 * written,
        left_open : (n : ℕ) (H : ℕ → ℕ) → P (H (after (two_to 30) n)) n → ℕ\nleft_open n H u = at (λ x. P _ x) n u\n\
        let (prelude, _) = alone.split_once("t : ").expect("the declaration");
        let (prelude, t) = alone.split_once("t : ").expect("the declaration");
        let (row, sort) = (c.table)
        let (s, _, m) = first_error(c, "s6");
        let (s, _, m) = first_error(c, "vw");
        let (s, k, m) = with(&src, |c| first_error(c, "cT"));
        let (said, calls) = stopped_comparing(&text, "bad", 1_000_000);
        let (said, calls) = stopped_comparing(&text, "bad", 400_000);
        let (said, calls) = stopped_comparing(&text, "wrong", 400_000);
        let (said, calls) = stopped_comparing(&text, "wrong", 400_000);
        let (said, calls) = stopped_comparing(text, name, 1_000_000);
        let (sig, clause) = t.split_once("\nt A f e k a =\n").expect("its clause");
        let [kept, small] = [large, "tt"].map(|it| {
        let [one, other] = calls.expect("the two calls are in the data, however long");
        let [one, other] = calls.expect("the two calls are in the data, however long");
        let _only = (src.contains(super::KERNEL_ONLY_PRE)).then(super::TheDoorLies::here);
        let alone = chained_lets(0, false);
        let alone = chained_lets(n, false);
        let argument = with(&format!("{PRE}\n{text}"), move |c| {
        let at = &src[d.errors[0].span.start as usize..d.errors[0].span.end as usize];
        let at = &src[d.errors[0].span.start as usize..d.errors[0].span.end as usize];
        let bad: Vec<_> = c
        let binders: String = (0..d).map(|k| format!("(p{k} : Eq pt pt) → ")).collect();
        let body: String = clause.lines().map(|l| format!("  {l}\n")).collect();
        let c = antt_terms::with_large_stack(move |stack| {
        let c = antt_terms::with_large_stack(move |stack| {
        let c = antt_terms::with_large_stack(move |stack| {
        let c = c.expect("opens");
        let c = check_modules(&["Top".into()], &mut modules, CheckOptions::under(limits));
        let c = checked_within(format!("{above}{t}"), 2_000);
        let c = checked_within(s, 20_000);
        let c = checked_within(src.clone(), steps);
        let c = run(src(arg));
        let chain = &chain;
        let chain = |it: &(_, String)| {
        let cut = one.ends_with(antt_text::print::CUT_MARKER);
        let d = c.decls.iter().find(|d| d.name == "e5").expect("e5").clone();
        let d = c.decls.iter().find(|d| d.name == "q").expect("q");
        let d = c.decls.iter().find(|d| d.name == "t").expect("t");
        let d = c.decls.iter().find(|d| d.name == "t").expect("t");
        let d = c.decls.iter().find(|d| d.name == "t").expect("t");
        let d = c.decls.iter().find(|d| d.name == "t").expect("t");
        let d = c.decls.iter().find(|d| d.name == "t").expect("t");
        let d = c.decls.iter().find(|d| d.name == "t").expect("t");
        let d = c.decls.iter().find(|d| d.name == "use").expect("use");
        let d = c.decls.iter().find(|d| d.name == "use").expect("use");
        let d = c.decls.iter().find(|d| d.name == "val").expect("val");
        let d = c.decls.iter().find(|d| d.name == "val").expect("val");
        let d = c.decls.iter().find(|d| d.name == name).expect("declared");
        let d = c.decls.iter().find(|d| d.name == name).expect("declared");
        let d = c.decls.last().expect("shares");
        let d = c.decls.last().expect("t");
        let d = c.decls.last().expect("t");
        let d = c.decls.last().expect("t");
        let d = c.decls.last().expect("w");
        let d = decl(n);
        let d = decl(n);
        let d = decls.iter().find(|d| d.name == "f").expect("f");
        let d = decls.iter().find(|d| d.name == "k").expect("k");
        let d = decls.iter().find(|d| d.name == "k").expect("k");
        let d = decls.iter().find(|d| d.name == "k").expect("k");
        let d = decls.iter().find(|d| d.name == n).expect("decl");
        let d = decls.iter().find(|d| d.name == n).expect("decl");
        let d = decls.iter().find(|d| d.name == n).expect("decl");
        let d = decls.iter().find(|d| d.name == n).expect("decl");
        let d = decls.iter().find(|d| d.name == n).expect("decl");
        let d = decls.iter().find(|d| d.name == name).expect("decl");
        let d = decls.iter().find(|d| d.name == name).expect("decl");
        let d = decls.iter().find(|d| d.name == name).expect(name);
        let d = test_of(unit_arg_program("_", wrap, ""));
        let d = test_of(unit_arg_program(hole, "g (f (N y))", k));
        let d = with(&program(a, b), |c| {
        let decls = with(&format!("{DATA}{text}"), |c| c.decls.clone());
        let decls = with(&format!("{DATA}{text}"), |c| c.decls.clone());
        let decls = with(&format!("{DATA}{text}"), |c| c.decls.clone());
        let decls = with(&format!("{DATA}{text}"), |c| c.decls.clone());
        let decls = with(&src, |c| c.decls.clone());
        let deep = (0..400).fold("x".to_string(), |t, _| format!("g x ({t})"));
        let e : (y : Type 1) → Id (Type 1) (m y) (F y) = λ y. refl in m z\n";
        let e =
        let e =
        let e =
        let e = &d.errors[0];
        let e = &get(n).errors[0];
        let e = (d.errors.iter().find(|e| e.kind == EK::BoundaryMismatch)).expect("a boundary refusal");
        let e = d.errors.first().expect("the kernel refuses the text");
        let e = refused.expect_err("a million λs do not fit 4 MiB");
        let each = format!("T2 ({f} ℕ) (ℕ → ");
        let expected = sums(&|n| format!("({n} + pow2 {power})"));
        let files = [("Rule", rule.to_string()), ("Top", top)];
        let free = many(antt_terms::store::Limits::DEFAULT_MAX_BYTES);
        let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("decl").clone();
        let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("decl").clone();
        let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("decl").clone();
        let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("decl").clone();
        let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("decl").clone();
        let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("decl").clone();
        let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("decl").clone();
        let head = |k: u32| format!("abbrev T{k} : (A : Type 0) ⦃x : C A⦄ → A → Type 0\n");
        let holds = "(_ : Holds _ _ m (id (id zero))) ".repeat(8);
        let kinds: Vec<_> = d.errors.iter().map(|e| e.kind.clone()).collect();
        let last = |text: String, bytes| {
        let levels: String = (1..=16)
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(20_000);
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(2_000);
        let limits = antt_terms::store::Limits::on(stack);
        let listed: Vec<String> = (e.message.found().iter())
        let lv = if level_written { "{ℓ} " } else { "" };
        let lv = if level_written { "{ℓ} " } else { "" };
        let m = format!("m{}", "x".repeat(longer));
        let many = |bytes| last(format!("many : B\nmany = {large}\n"), bytes);
        let more = |i: usize| format!("({}five{})", "suc (".repeat(i), ")".repeat(i));
        let mut g = String::from("A");
        let mut g = String::from("a");
        let mut gt = String::from("A");
        let mut modules = MemoryModules(files.map(|it| (it.0.into(), it.1)).into_iter().collect());
        let mut src = format!("{prelude}abbrev d0 : {ty}\nd0 A f a y = a\n");
        let n = format!("{}zero{}", "(suc ".repeat(size), ")".repeat(size));
        let n = format!("{}zero{}", "(suc ".repeat(size), ")".repeat(size));
        let named = |it: &&(_, String)| {
        let named = |it: &&(_, String)| {
        let names = (0..pairs)
        let names: Vec<String> = (0..n).map(|i| format!("y{i}")).collect();
        let nest = |of: &str, last: &str| format!("{}{last}{}", of.repeat(n), ")".repeat(n));
        let notes = format!("{:?}", d.notes);
        let numbers: crate::hash::Set<_> = said
        let o = (d.obligations.iter())
        let of = |name: &str| {
        let on_a_small_stack = move || {
        let over =
        let over = last(over, 1 << 25);
        let own = sums(&|n| format!("(pow2 {power} + {n})"));
        let quoted = Vec::from_iter(note.split('`').skip(3).step_by(2).map(String::from));
        let recorder = crate::incr::Recorder::enabled();
        let rule = |(k, it): (usize, &(&str, &str, &str, &str))| match named.get(k) {
        let s = format!(
        let s = format!(
        let s = src(arg);
        let said = c.decls.last().expect("t").errors[0].message.finding();
        let said = c.decls.last().expect("t").errors[0].message.finding();
        let said = c.decls.last().expect("t").errors[0].message.to_string();
        let said = d.errors[0].message.finding();
        let said = d.errors[0].message.finding();
        let said = d.errors[0].words();
        let said = d.errors[0].words();
        let said = e.message.finding();
        let said = e.words();
        let said = e.words();
        let said = many(1 << 22).errors[0].message.finding();
        let seen = crate::elab::seen::Seen::new(&c.table, &c.globals, &recorder);
        let src = format!(
        let src = format!(
        let src = format!(
        let src = format!(
        let src = format!("{DATA}{text}");
        let src = format!("{PRE}\nabbrev t : ℕ\nt = {}zero\n", "id ".repeat(depth));
        let steps = with(fixture, |c| {
        let steps = with(fixture, |c| {
        let steps = |level_written: bool| {
        let steps = |level_written: bool| {
        let sums = |sum: &dyn Fn(String) -> String| {
        let text = format!(
        let text = format!(
        let text = format!(
        let text = format!(
        let the_mistake = ["pow2 21".to_string(), "pow2 20".to_string()];
        let the_two = definition.map_or_else(
        let thread = std::thread::Builder::new().stack_size(STACK);
        let thread = thread.spawn(on_a_small_stack).expect("a thread");
        let top = c.modules.iter().find(|it| it.name == "Top").expect("Top");
        let ty = "(A : Type 0) (f : A → A → A) (a y : A) → A";
        let unread = unread("h");
        let wanted = format!(
        let way = if said.contains(&format!("`{one}` and `{other}`")) {
        looked_up : {A : Type 0} ⦃d : (a : A) → Is A a⦄ → P (λ a. pick (λ _. (d a).v) zero) → ℕ\nlooked_up p = zero\n\n\
        map_id (cons a l) = ap (_ ∷◌) (map_id l)\n"
        map_id : {{A : Type 0}} (l : List A) → Path (List A) (map (λ a. a) l) l\n\
        map_id nil = λ i. nil\n\
        match &*d.name {
        match name.strip_prefix('t').and_then(|k| k.parse::<usize>().ok()) {
        matches!(
        matches!(
        mod _ (n m : ℕ) (e : Path ℕ n m) (H : ℕ → ℕ) (v : (x : ℕ) → Q _) where\n  mutual\n    \
        None => said,
        nx : {n : ℕ} → Ok n → M (Ok (suc n))\nnx o = ret ok\n\nt : Ok zero → M ℕ\n";
        of(name)
        other => panic!("{other:?}"),
        p3.errors[0]
        panic!("{:#?}", of("inferred"))
        plain : (c : ℕ) (ms : List Move) (m : Move) → All c (cons m ms) → ℕ\nplain c ms m h = of _ _ m h\n\
        pre.is_empty(),
        pub drop : {f : ℕ → ℕ} → Fn f → ℕ\ndrop a = zero\n";
        pub seq : {f g : ℕ → ℕ} → Fn f → Fn g → Fn (λ x. f (g x))\nseq a b = fn _\n\n\
        rd : Dm ℕ (λ k s. k s s)\nrd = mk _\n\nabbrev drop : {A : Type 1} → A → ℕ\ndrop a = zero\n\n";
        record Is (A : Type 0) (a : A) : Type 0 where\n  v : List ℕ\n\n\
        record Move : Type 0 where\n  kind : Kind\n  said : ℕ\n\
        record One : Type 0 where\n\
        record P {A : Type 0} (f : A → ℕ) : Type 0 where\n  v : ℕ\n\nrecord R (d : ℕ → List ℕ) : Type 0 where\n  v : ℕ\n\n\
        record St : Type 0 where\n  seed : ℕ\n{}\
        rows.iter()
        said.contains(
        said.contains(
        said.contains("`Type 1`") && said.contains("`Type 0`"),
        said.contains("gone on to compute `g3 7 5 20` and `g3 ?0 ?1 20`: the first two calls")
        said.contains("it stopped while comparing two types")
        said.contains("it stopped while comparing two types")
        said.contains("outgrew the memory limit")
        said.contains("the two types differ only where one has `2730` (expected)")
        said.contains(&format!(
        said.contains(&format!(
        said.contains(&format!(
        section : {{A : Type 0}} (a : A) (l r : List A) → Path (List A) l r → Path (List A) (a ∷ l) (a ∷ r)\n\
        section a l r ih = ap (_ ∷◌) ih\n\
        shares : (k n : ℕ) → ((t : Tree) (r : At t) (w : At t → ℕ) → P (w r) n) → ((t : Tree) → (At t → (At t → ℕ) → ℕ) → ℕ) → ℕ\n\
        shares k n u given = let t0 : Tree = leaf (second n k) in {lets}given t16 (λ r w. at (λ x. P _ x) n (u t16 r w))\n"
        signature("left", "_ _", "s _"),
        signature("right", "_ _", "_ t"),
        signature("written", "s t", "s t"),
        Some((before, after)) => {
        Some(EK::TypeMismatch),
        src + &format!("  let u : A = h A (λ y. e (d{n} A f a y)) in\n").repeat(3) + "  u\n"
        src += "abbrev h : (A : Type 0) {a : A} → ((y : A) → a ≡ a) → A\nh A {a = a} _ = a\n\
        src += &format!(
        src += &format!("t{k} : {binders} → ℕ\nt{k} {names} = {body}\n");
        Status::Admitted,
        step(0, 16),
        step(1, 16),
        step(2, 16),
        steps(chained_lets(14, false)),
        steps(chained_lets(14, true)),
        steps.push(d.steps.elaboration);
        steps[0],
        steps[1]
        steps[1] < 2 * steps[0],
        String::from_iter((0..16).map(|k| format!("let t{} : Tree = node t{k} t{k} in ", k + 1)));
        String::from_iter((0..256).map(|k| format!("p{k} "))),
        super::growth::cost(src, Status::Admitted).steps
        super::growth::cost(text, Status::Admitted)
        super::without_the_place(k.errors[0].words())
        t : ℕ → (ys : List ℕ) → P ys → ℕ\nt zero ys a = zero\nt (suc n) ys a = of a\n"
        t = let a : Tr = _ in let b : Tr = _ in let p : Id Tr a (nd b b) = refl in let q : Id Tr b a = refl in a\n";
        text += &format!(
        text += &format!("abbrev n{size} : ℕ\nn{size} = {n}\n");
        thread.join().expect("neither pass panics")
        told.contains("quoted") && told.contains("named"),
        told.insert(way);
        tree = format!("(f {tree} {tree})");
        true => {
        twice[0] + twice[1] < (once[0] + once[1]) * 5 / 4,
        two : {{M : Type 0}} → (ℕ → F zero → P M) → M → ℕ\ntwo h m = zero\n"
        under_ap : (g : ℕ → ℕ → ℕ) (k n m : ℕ) → Path ℕ n m → Path ℕ (g k n) (g k m)\n\
        under_ap g k n m e = ap (λ x. g _ x) e\n\
        unread("e"),
        use crate::session::{CheckOptions, MemoryModules, check_modules};
        use0.errors[0].message.finding().contains("dimension"),
        Vec::from_iter(c.decls.iter().map(|d| (d.name.clone(), d.status)))
        w : {of}\nw = h\n  where\n    h : {of}\n    \
        with(&src, move |c| {
        with(&src, |c| {
        with(&src, |c| {
        with(&src, |c| {
        with(&src, |c| {
        with(&text(n), move |c| {
        with(&text, move |c| {
        within : (xs : List ℕ) (m : ℕ) → Q xs m → ℕ\nwithin xs m a = of_one _ m a\n"
        |c| c.decls.iter().find(|d| d.name == "f").expect("f").clone(),
        |c| c.decls.iter().find(|d| d.name == "h").expect("h").clone(),
        |c| c.decls.iter().find(|d| d.name == "k").expect("k").clone(),
        |c| c.decls.iter().find(|d| d.name == "l").expect("l").clone(),
        |c| c.decls.iter().find(|d| d.name == "s").expect("s").clone(),
        |c| c.decls.iter().find(|d| d.name == "t").expect("t").clone(),
        |c| {
        |c| {
        |c| {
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
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if said.contains("too long to quote here") {
        } else {
        })
        })
        })
        })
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
        });
        });
        });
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
        };
        };
        };
        };
      go : ℕ → ℕ
      go m = suc m
    "  abbrev inside : ℕ\n  inside = zero\n",
    "  data inside : Type 0 where\n    mk : inside\n",
    "  record inside : Type 0 where\n    held : ℕ\n",
    #[allow(non_snake_case)]
    (
    (said, e.unfolded_first())
    )
    )
    )
    )
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // (`head {x = …}` straight after the head's name is refused at these two, for that reason)
    // (`k0` in the last line, `q = g k0 (λ n. rfl)`: columns 7 to 8)
    // (a `let`-bound entry is an argument of the place beside what was cut)
    // (a constructor of ONE data type refines `?F n` to `Vec ?A ?i` and goes
    // (a level metavariable: the edit is the head's level-argument list; a hole: to fill it)
    // (it names the edit that decides the metavariable, and where it stands is the error's place)
    // (measured: 3,793)
    // (one walk of the 64 leaves of `R` costs more than either margin, and would fail the test)
    // (Outside a block, under a proof's binder, which stands in a telescope under no level.
    // (so it is where a case of an `elim` with no motive leaves a part of the field open: the declaration's obligation, docs/elaborator/matches/ §9.7)
    // (the control: the same check waits in a function that is in no block, where nothing is left behind)
    // (the count of steps that the two calls took is written `N`)
    // (the function; the face; the body as it computes there and as it must be)
    // (the pruning the read occurrence forces is made, and then the other mentions nothing it
    // (the report's edit for one left unsolved is the same as a template)
    // (the report's edit for one left unsolved is the same as a template; so it is where an `elim` with no motive matches on such a term: the match goes through, since the head of the type is
    // (the type of `y` on the left names levels that are found later)
    // (what the check gives may mention an argument that stands before the matched one: a right text too)
    // `idT ℕ`: the type argument is the universe `ℕ` inhabits, found from its sort — admitted
    // `tail xs`: the type argument is solved from `xs : List ℕ` before `elim` asks the kernel for
    // `{A = _}` is determined by `zero : ℕ` and the declaration is admitted
    // a variable out of scope beneath a unit-typed argument inside a projection's principal
    // and a variable out of scope where conversion DOES look is the failure it always was,
    // and each implicit is then solved through that telescope (the hole stays a goal)
    // and NOT made where the walk, following such a chain, meets the unit-typed argument
    // argument after it, and the neutral it waits on)
    // at the horizon): the question is spelled with the functions kept folded whatever else is
    // bad: the same wait, but ?F := λ n. Bool makes the first `ℕ ≟ Bool` — false: an error at
    // domain of the Π the λ is an argument at)
    // each closes over binders whose types bind a dimension / a proof / a cofibration variable,
    // good: ?F zero ≟ Bool waits, ?F := λ n. Bool from the second argument, the first now holds
    // Guards against taking it for one that was cut.)
    // is no failure either: the one element is written there
    // known, and what is left open is the declaration's obligation: docs/elaborator/matches/ §9.7.)
    // may not), and beneath a λ whose bound variable heads the application (its type is the
    // meets the binder's `ℕ`, a located mismatch instead of "cannot say its type")
    // nothing, and asking the kernel about it is the located user error
    // omitted: `F {?ℓ} sixteen` against `F {0} sixteen` are two heads to the machine; both are
    // on, §4.5 — so `vcons zero`, under-applied, now fails where its missing field `Vec A n`
    // still goes on at its own type, as a λ-written twin would: a goal, an obligation, no error
    // substituted, so the ignored argument is still in it
    // the `_` : P (λ*. …) — closed over i, [ i = 0 ], P, p, with the system read back under i = 0
    // the argument whose check had waited, not an "unsolved" entry
    // the limit stops it — naming `F` and the level of `mk` (whence `F`'s)
    // the same comparison either way, give or take the level metavariable's own bookkeeping
    // the scrutinee's type, so `len` is admitted; `List _` in a SIGNATURE is determined by
    // the single definition, as it always was
    // the waiting comparison's located error — the optimistic continuation leaks nothing
    // through a clause-defined function stuck on it too (an eliminator's frame)
    // type names another implicit (`pick`'s `{A} {x : A}`; `pick2`'s `{u : Wrap A}`, settled only
    // unfolded, so is `leaves` inside them, `grow` is evaluated to feed it, the tree is built, and
    // when the comparison can only WAIT — the goal is a hole's, or no pattern — the constructor
    // written: one head, the spines agree, admitted well under the limit
    // … also when the same metavariable stands at an unread position beside the read one
    // … also where the clause body, or a later function's, reaches a solved implicit whose own
    // … and when what it waited for turns out false, the declaration is rejected at `suc` with
    // … through a clause-defined function stuck on a variable (an eliminator's frame: the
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
    ];
    ];
    ];
    ];
    ];
    ];
    a : A
    a : A
    a : A
    a0 : A
    a0 : ℕ → XA
    a1 : B → A
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    ap : (k : ℕ) (i : 𝕀) → XA [ i = 0 ↦ a0 k | i = 1 ↦ a0 k ]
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
    assert!(!format!("{:?}", d.notes).contains("internal:"), "{d:#?}");
    assert!(!format!("{:?}", d.notes).contains("internal:"), "{d:#?}");
    assert!(!said.contains("?ℓ"), "{said}");
    assert!(!said.contains("In plain terms"), "{said}");
    assert!(!said.contains("possible cause"), "{said}");
    assert!(!said.contains('?'), "{said}");
    assert!(!said.contains('?'), "{said}");
    assert!(2 * steps > of("inferred").steps.elaboration, "{steps}");
    assert!(bad.obligations.is_empty(), "{bad:?}");
    assert!(d.errors.is_empty() && d.obligations.is_empty(), "{d:?}");
    assert!(d.errors.is_empty() && d.obligations.is_empty(), "{d:?}");
    assert!(d.errors.is_empty() && d.obligations.is_empty(), "{d:?}");
    assert!(d.errors.is_empty(), "{d:?}");
    assert!(d.errors.is_empty(), "{d:?}");
    assert!(d.errors.is_empty(), "{d:?}");
    assert!(d.notes.iter().any(told), "{d:#?}");
    assert!(d.steps.elaboration < 20_000, "{}", d.steps.elaboration);
    assert!(d.steps.elaboration < 2_000, "{}", d.steps.elaboration);
    assert!(e.message.finding().contains("does not hold"), "{bad:?}");
    assert!(errors > 0, "rejected with a located error, not a panic");
    assert!(errors > 0, "rejected with a located error, not a panic");
    assert!(errors.is_empty(), "{errors:?}");
    assert!(h4.errors.is_empty(), "{h4:?}");
    assert!(k == Some(super::KERNELS_KIND), "{k:?} {m}");
    assert!(left < once + 100, "left {left}, once {once}");
    assert!(left < written + 100, "left {left}, written {written}");
    assert!(left_out < 2 * written, "{left_out} against {written}");
    assert!(len.errors.is_empty(), "{len:?}");
    assert!(note.starts_with(words), "{note}");
    assert!(notes.contains("as in `abbrev cmp φ Φ"), "{notes}");
    assert!(ok.obligations.is_empty());
    assert!(p1.errors.is_empty(), "{p1:?}");
    assert!(pj.auxiliary.len() > 1);
    assert!(said.contains("requires `λ p. suc p.0` there"), "{said}");
    assert!(said.contains("where `0` is wanted"), "{said}");
    assert!(steps < 10_000, "{steps}");
    assert!(steps < 5_000, "{steps}");
    assert!(steps("_") < 2 * steps("0"));
    assert!(steps(10) < 2 * steps(1));
    assert!(u.errors.is_empty(), "{u:?}");
    assert!(unsolved.is_empty(), "{unsolved:?}");
    assert!(walked(100).iter().all(Result::is_ok));
    assert!(with(&src, Checked::accepted));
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
    assert_eq!((nf.expect("nf").trim(), made), ("tt", 0));
    assert_eq!((rows("holed").len(), &of("holed").notes[..]), (1, &[][..]));
    assert_eq!(at, "suc", "{p3:?}");
    assert_eq!(at, "zero", "located at the waiting argument: {bad:?}");
    assert_eq!(bad.errors.len(), 1, "{bad:?}");
    assert_eq!(bad.errors[0].kind, EK::TypeMismatch, "{bad:?}");
    assert_eq!(bad.errors[0].kind, EK::TypeMismatch, "{bad:?}");
    assert_eq!(bad.status, Status::Rejected);
    assert_eq!(bad.status, Status::Rejected, "{bad:#?}");
    assert_eq!(bad.status, Status::Rejected, "{bad:?}");
    assert_eq!(bad.status, Status::Rejected, "{bad:?}");
    assert_eq!(c11.errors[0].kind, EK::TypeMismatch, "{c11:?}");
    assert_eq!(calls, None);
    assert_eq!(calls, None, "{said}");
    assert_eq!(calls, Some(["g m 20".to_string(), "g m 19".to_string()]));
    assert_eq!(calls, Some([one.to_string(), other.to_string()]));
    assert_eq!(crate::report::note_kind(note), Some("solved-late"));
    assert_eq!(d.errors[0].kind, EK::BoundaryMismatch, "{d:?}");
    assert_eq!(d.obligations.len(), 1);
    assert_eq!(d.obligations.len(), 1, "{d:?}");
    assert_eq!(d.obligations[0].origin.describe, "`_`");
    assert_eq!(d.status, Status::Admitted, "a chain of three: {d:?}");
    assert_eq!(d.status, Status::Admitted, "{d:#?}");
    assert_eq!(d.status, Status::Admitted, "{d:#?}");
    assert_eq!(d.status, Status::Admitted, "{d:#?}");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(d.status, Status::Rejected, "{d:#?}");
    assert_eq!(d.status, Status::Rejected, "{d:#?}");
    assert_eq!(d.status, Status::Rejected, "{d:#?}");
    assert_eq!(d.status, Status::Rejected, "{d:#?}");
    assert_eq!(d.status, Status::Rejected, "{d:?}");
    assert_eq!(d.status, Status::Unsolved, "{d:?}");
    assert_eq!(d.status, Status::Unsolved, "{d:?}");
    assert_eq!(d.status, Status::Unsolved, "{d:?}");
    assert_eq!(d.status, Status::Unsolved, "{d:?}");
    assert_eq!(ds[0].status, Status::Admitted, "{:?}", ds[0]);
    assert_eq!(ds[1].status, Status::HasHoles, "{:?}", ds[1]);
    assert_eq!(ds[2].status, Status::Admitted, "{:?}", ds[2]);
    assert_eq!(ds[3].status, Status::Admitted, "{:?}", ds[3]);
    assert_eq!(e.kind, EK::TypeMismatch, "{bad:?}");
    assert_eq!(ends.status, Status::Admitted, "{ends:?}");
    assert_eq!(field.ty.glued, "ℕ");
    assert_eq!(get("c7").status, Status::Admitted, "{:?}", get("c7"));
    assert_eq!(good.status, Status::Admitted, "{good:?}");
    assert_eq!(h4.status, Status::HasHoles, "{h4:?}");
    assert_eq!(k.errors[0].kind, EK::CannotInfer, "{k:?}");
    assert_eq!(k.status, Status::Rejected, "{k:?}");
    assert_eq!(kernel_steps(""), kernel_steps(" {A = ℕ → ℕ}"));
    assert_eq!(len.status, Status::Admitted, "{len:?}");
    assert_eq!(line.status, Status::Admitted, "{line:?}");
    assert_eq!(listed, ["f (seg n i) = suc n"], "{:?}", d.errors);
    assert_eq!(listed.len(), 6, "{listed:?}");
    assert_eq!(listed[3..], ["ℕ", "n", "suc n"], "{listed:?}");
    assert_eq!(nf.expect("admitted").trim(), "λ X F z. F z");
    assert_eq!(nf7.as_deref(), Some("suc zero"));
    assert_eq!(noted, [true, false]);
    assert_eq!(o.decided_by[0].edit, "packL … {X = ▢}");
    assert_eq!(o.decided_by[0].edit, "tagF {n = ▢}");
    assert_eq!(o.decided_by[0].edit, "tagL … {n = ▢}");
    assert_eq!(ok.status, Status::Admitted, "{ok:#?}");
    assert_eq!(ok.status, Status::Admitted, "{ok:?}");
    assert_eq!(open.status, Status::Unsolved, "{:?}", open.errors);
    assert_eq!(owed.status, Status::Unsolved, "{:?}", owed.errors);
    assert_eq!(p.status, Status::Admitted, "{p:?}");
    assert_eq!(p1.status, Status::Unsolved, "{p1:?}");
    assert_eq!(p3.errors[0].kind, EK::TypeMismatch, "{p3:?}");
    assert_eq!(p3.status, Status::Rejected, "{p3:?}");
    assert_eq!(q.errors[0].kind, EK::CannotInfer);
    assert_eq!(q.status, Status::Rejected);
    assert_eq!(s, Status::Admitted, "{m}");
    assert_eq!(s, Status::Admitted, "{m}");
    assert_eq!(s, Status::Rejected, "{m}");
    assert_eq!(status, Status::Admitted);
    assert_eq!(status, Status::Admitted);
    assert_eq!(status, Status::Rejected);
    assert_eq!(status, Status::Rejected);
    assert_eq!(trees.len(), pj.auxiliary.len(), "{:#?}", pj.auxiliary);
    assert_eq!(u.status, Status::Admitted, "{u:?}");
    assert_eq!(use0.errors[0].kind, EK::CannotInfer, "{use0:?}");
    assert_eq!(use0.status, Status::Rejected, "{use0:?}");
    assert_ne!(d.status, Status::Admitted, "{d:?}");
    assert_ne!(d.status, Status::Admitted, "{d:?}");
    b : B
    b : B
    b : B
    b : B
    b0 : XA → XB
    bad : (i : 𝕀) → [ i = 0 ] → Bool
    bad i = [ i = 0 ↦ pickU true | i = 0 ↦ ko (λ A B e j a b. vin j a (honest (e.0 a) b)) true ]",
    beside_a_repeated_variable(&forced, Status::Admitted);
    beside_a_repeated_variable(&open, Status::Unsolved);
    beside_a_repeated_variable(&rows, Status::Admitted);
    beside_a_repeated_variable(&rows, Status::Unsolved);
    beside_a_repeated_variable(&written, Status::Admitted);
    bq : (k : ℕ) (i j : 𝕀) → XB [ i = 0 ↦ b0 (ap k j) | i = 1 ↦ b0 (ap k j) | j = 0 ↦ b0 (a0 k) | j = 1 ↦ b0 (a0 k) ]
    c0 : XB → XC
    cons : Tree → Forest → Forest
    const DATA: &str = "\
    const DATA: &str = "\
    const DATA: &str = "\
    const DATA: &str = "\
    const DATA: &str = "\
    const STACK: usize = 4 << 20;
    cp : (k : ℕ) (i : 𝕀) → XC [ i = 0 ↦ c0 (bq k i i) | i = 1 ↦ c0 (b0 (a0 k)) ]
    else {
    eprintln!(
    eprintln!(
    es : O → E
    ez : E
    fc : Tr → Fo → Fo
    fn : Fo
    fn run(n: usize) -> std::time::Duration {
    fn src(level_written: bool) -> String {
    fn src(level_written: bool, depth: usize) -> String {
    fn src(n: usize) -> String {
    for (a, b) in [(lu, lv), (lv, lu)] {
    for (composite, told) in [("(λ x. f (g x))", 1), ("(after f g)", 0)] {
    for (first, call) in [
    for (hole, k) in [("zero", ""), ("y", "{k = g tt} ")] {
    for (k, [binders, names, body]) in texts.iter().enumerate() {
    for (n, blank, edit) in [
    for (n, ending) in rows {
    for (n, ending) in rows {
    for (n, said) in [
    for (n, told) in [(8, 0), (16, 1)] {
    for (n, whose, edit) in [
    for (n, x) in [("badLate", "B"), ("badField", "X")] {
    for (name, body, face) in [("off", "suc m", "`j = 0`"), ("square", "n", "`j = 1`")] {
    for (name, has_one) in [("ℕ", true), ("S¹", false)] {
    for (name, status) in statuses {
    for (name, what, found, required) in [
    for (other, told) in [("", 1), ("data Q : Type 0 where\n  both : Q\n\n", 0)] {
    for (own, expected) in [("2 + 3", "3 + 2"), ("ign 1 (pow2 20)", "ign 2 (pow2 20)")] {
    for (pairs, power, shown) in [(8, 8, true), (14, 9, true), (28, 10, false)] {
    for (t, told) in [
    for (text, face, sides) in [
    for (text, holds) in [
    for (text, name, [one, other]) in [
    for (text, name, at) in [
    for (what, src) in [
    for (what, src) in [
    for (what, text, definition) in [
    for _ in 0..10 {
    for arg in ["", "{n = zero} "] {
    for arg in ["{n = zero} ", ""] {
    for backward in [false, true] {
    for d in &c.decls {
    for d in &checked_within(text(&above, quoted[2]), 100_000).decls {
    for d in &checked_within(text, 1_000_000).decls {
    for d in [&p1, &p2] {
    for d in [&waited, &direct] {
    for depth in [24usize, 40] {
    for fixture in [
    for fixture in [
    for i in 1..=n {
    for longer in (0..=1200).step_by(100) {
    for n in [
    for n in [
    for name in ["t", "u"] {
    for name in ["use", "use3", "use4"] {
    for name in ["written", "inside", "found"] {
    for refused in walked(1_000_000) {
    for size in [1, 300, 2000] {
    for steps in [42_000, 50_000] {
    for text in [
    for text in [
    for wrap in [
    format!(
    format!(
    format!(
    format!("let x0 = tt in {lets}x0")
    grows_less_than(6, [10, 40], Status::Admitted, |n| chained_lets(n, false));
    grows_less_than(6, [10, 40], Status::Admitted, |n| {
    grows_less_than(6, [10, 40], Status::Admitted, |n| {
    grows_less_than(6, [20, 80], Status::Admitted, text);
    grows_less_than(6, [20, 80], Status::Admitted, |n| {
    grows_less_than(6, [200, 800], Status::Admitted, |d| {
    grows_less_than(6, [250, 1000], Status::Admitted, |d| {
    grows_less_than(6, [500, 2000], Status::Admitted, |n| {
    grows_less_than(8, [14, 28], Status::Admitted, |n| {
    grows_less_than(8, [16, 64], Status::Admitted, |n| {
    ign : ((i : 𝕀) → [ i = 0 ] → Bool) → ℕ → ℕ
    ign : ((i : 𝕀) → [ i = 0 ] → Bool) → ℕ → ℕ
    ign : ((i : 𝕀) → [ i = 0 ] → Bool) → ℕ → ℕ
    ign : ((i : 𝕀) → [ i = 0 ] → Bool) → ℕ → ℕ
    ign : ((i : 𝕀) → [ i = 0 ] → Bool) → ℕ → ℕ
    ign f m = m
    ign f m = m",
    ign f m = m",
    ign f m = m",
    ign f m = m",
    leaf : ℕ → Tree
    let ([(what, at, steps)], [(noted_at, note)]) =
    let (bad, good) = with(&src, |c| {
    let (decls, nf7) = with(&src, |c| (c.decls.clone(), c.normal_form("c7").ok()));
    let (ends, line) = with(&src, |c| {
    let (h, e) = (blank("F"), blank("G"));
    let (k_level, k_hole) = with(&src, |c| {
    let (len, k) = with(&src, |c| {
    let (lu, lv) = ("let u : A = _ in", "let v : ℕ → U = λ y. _ in");
    let (many, n26) = (nest("twice", 12, "suc"), nest("suc", 26, "zero"));
    let (n, large_n) = (10_000, 40_000);
    let (n12, n25) = (number(12), number(25));
    let (nf, made) = with(&text(10), |c| {
    let (ok, bad) = with(
    let (once, left, written) = spent;
    let (once, twice) = (steps("p a"), steps("p q"));
    let (p, q) = with(
    let (p1, p2) = with(&src, |c| {
    let (pre, d) = with(&src, |c| {
    let (ps, tts) = (
    let (rest, to_tell) = (
    let (s, _, m) = with(&beside_fine, |c| first_error(c, "cT"));
    let (s, _, m) = with(&fine, |c| first_error(c, "cT"));
    let (s, k, m) = with(&single, |c| first_error(c, "s2"));
    let (said, _) = stopped_comparing(named, "p", 400_000);
    let (said, _) = stopped_comparing(text, "stuck", 1_000_000);
    let (said, _) = stopped_comparing(two, "stuck", 400_000);
    let (said, calls) = stopped_comparing(
    let (said, calls) = stopped_comparing(text, "p", 400_000);
    let (said, calls) = stopped_comparing(text, "p", 400_000);
    let (said, calls) = stopped_comparing(text, "q", 400_000);
    let (status, elab, kernel) = with(&src, |c| {
    let (status, errors) = with(&src, |c| {
    let (status, errors) = with(&src, |c| {
    let (status, unsolved, errors) = with(
    let (use0, u) = with(&src, |c| {
    let (waited, direct) = with(&src, |c| {
    let (written, inferred) = antt_terms::with_large_stack(|_| {
    let (written, inferred) = antt_terms::with_large_stack(|_| {
    let (written, left_out) = (
    let [one, other] = ["five + pow2 20", "pow2 20 + five"];
    let [written, inferred] = ["written", "inferred"].map(|name| {
    let [written, left, right] = with(&src, |c| {
    let A : Type 0 = _ in
    let A : Type 0 = _ in
    let a : ℕ = app2 {k}F1 in
    let a_generalized_argument = format!(
    let a_sibling_call = format!(
    let above = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Ok (n : ℕ) : Type 0 where\n  ok : Ok n\n\n\
    let above = "data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev Wp {ℓ} : Type ℓ → Type (ℓ + 1)\nWp A = (A → ℕ → Type ℓ) → ℕ → Type ℓ\n\n\
    let above = format!("{}\n{}\n", quoted[0], quoted[1]);
    let alone = format!(
    let apart = " >>= (λ x. ret (suc x))".repeat(300);
    let at = &src[e.span.start as usize..e.span.end as usize];
    let at = &src[p3.errors[0].span.start as usize..p3.errors[0].span.end as usize];
    let B : Type 0 = _ in
    let b : ℕ = F2 zero (mk zero) in
    let bad = decl("badLate");
    let bad = get("bad");
    let bad = with(&src(1), pick);
    let began = "it stopped while comparing two types, and had gone on to compute ";
    let beside_a_dependent_implicit = block(
    let beside_a_let = format!(
    let beside_fine = block(
    let binds = String::from_iter((1..300).map(|k| format!("  o{k} ← nx o{}\n", k - 1)));
    let blank = |of: &str| format!("(λ j. let a : ℕ = _ in let b : {of} a = _ in b)");
    let block = |leaf_clause: &str| {
    let by_e = "(n m : ℕ) (e : Path ℕ n m) → P (at0 (λ i. e i)) n";
    let c = antt_terms::with_large_stack(move |stack| crate::session::check_file(text, stack));
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = check_file(src, antt_terms::StackBudget::UNLIMITED);
    let c = checked_within(
    let c = checked_within(
    let c = checked_within(a_blank_handed_down_between_two_numbers(), 50_000_000);
    let c = checked_within(format!("{PRE}{NUMBERS_AND_PATHS}{text}"), steps);
    let c = checked_within(src.clone(), 50_000_000);
    let c = checked_within(text("", "λ x. mul (f x) (g (f x))"), 20_000);
    let c = checked_within(text(&[]), 2_000_000);
    let c = checked_within(text(&[pasted(notes[1]), pasted(notes[0])]), 20_000);
    let c = run(src(""));
    let c = run(src("{0} "));
    let c11 = get("c11");
    let c12 = get("c12");
    let c: Checked =
    let call = src.find("inferred f = lem").expect("the call") + "inferred f = ".len();
    let calls = |k, n| format!("{}x{}", format!("f{k} (").repeat(n), ")".repeat(n));
    let chain = "\
    let chain: String = (1..=depth)
    let chain: String = (2..=20)
    let d = c
    let d = c.decls.iter().find(|d| d.name == "p").expect("p");
    let d = c.decls.iter().find(|d| d.name == "p").expect("p");
    let d = c.decls.iter().find(|d| d.name == "test").expect("test");
    let d = c.decls.iter().find(|d| d.name == "toy").expect("toy");
    let d = c.decls.iter().find(|d| d.name == "use").expect("use");
    let d = c.decls.iter().find(|d| d.name == "use").expect("use");
    let d = c.decls.iter().find(|d| d.name == "wrong").expect("wrong");
    let d = c.decls.iter().find(|d| d.name == name).expect("declared");
    let d = c.decls.last().expect("t");
    let d = decls.iter().find(|d| d.name == "by-pattern").expect("decl");
    let d = decls.iter().find(|d| d.name == "f").expect("f");
    let d = decls.iter().find(|d| d.name == "m5").expect("m5");
    let d = decls.iter().find(|d| d.name == "p").expect("p");
    let d = test_of(unit_arg_program("_", "g (f (N y))", ""));
    let d = test_of(unit_arg_program("_", "plus n0 (g (f (N y)))", ""));
    let d = test_of(unit_arg_program("_", "suc (N y)", ""));
    let d = test_of(unit_arg_program("zero", "(pr (f y)).0", ""));
    let d = test_of(unit_arg_program("zero", "plus y zero", ""));
    let d = with(
    let d = with(
    let d = with(
    let d = with(
    let d = with(
    let d = with(
    let d = with(&src, |c| {
    let d = with(&src, |c| {
    let d = with(chain, |c| {
    let d = with(src, |c| {
    let decl = |n: &str| {
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(src, |c| c.decls.clone());
    let decls = with(src, |c| c.decls.clone());
    let decls = with(src, |c| c.decls.clone());
    let decls = with(src, |c| c.decls.clone());
    let decls = with(src, |c| c.decls.clone());
    let deep = |f: &str, end: &str| {
    let depth = 34;
    let depth = 66;
    let ds = with(&src, |c| {
    let DUPS = format!("{}zero{}", "dup (".repeat(22), ")".repeat(22));
    let e : (y : ℕ) → PT A = λ y. mkPT (Top {{0}} (HT (v y))) in
    let e = "(k n m : ℕ) (e : Path ℕ n m)";
    let e = &bad.errors[0];
    let e = &d.errors[0];
    let e = &d.errors[0];
    let e = &d.errors[0];
    let e = &d.errors[0];
    let e = &d.errors[0];
    let e = (d.errors.iter().find(|e| e.kind == EK::BoundaryMismatch)).expect("a boundary refusal");
    let e = (d.errors.iter().find(|e| e.kind == EK::BoundaryMismatch)).expect("a boundary refusal");
    let e1 : (y : ℕ) → PT B = λ y. mkPT (Top {0} (HT (w y))) in
    let e2 : (y : ℕ) → PT A = λ y. mkPT (Top {0} (K B (v y))) in
    let each = String::from_iter((0..200).map(|k| format!("(a{k} : _) → Id _ a{k} {k} → ")));
    let each = |line: &dyn Fn(usize) -> String| String::from_iter((0..8).map(line));
    let f = |k: usize| format!("f{}", k % 8);
    let F1 : (y : ℕ) → R ({wrap}) → ℕ = λ y r. zero in
    let F2 : (y : ℕ) → P (N y) → ℕ = λ y p. zero in
    let face = "(j : 𝕀) (g : ([ j = 0 ∨ j = 1 ] → ℕ) → ℕ)";
    let field = d
    let fine = block(
    let first = decl("openFirst");
    let first = |it: &str| notes.iter().position(|note| note.starts_with(it));
    let forced = [
    let g = d.goals.first().expect("a goal");
    let get = |n: &str| decls.iter().find(|d| d.name == n).expect("decl").clone();
    let get = |n: &str| decls.iter().find(|d| d.name == n).expect("decl");
    let get = |name: &str, first: &str| {
    let h4 = get("h4");
    let helper = |g| format!("    {g} : B → B\n    {g} tt = k e ff\n    {g} ff = k e tt\n");
    let helpers = ["g", "h", "j"].map(helper).concat();
    let ignored = block(
    let in_a_later_function = block(
    let it = "at (λ x. P _ x) n u";
    let it = "at (λ x. P _ x) n u";
    let kernel_steps = |written: &str| {
    let large = "chain (λ x. rf) (λ x. rf) (λ x. rf) (λ x. rf)";
    let large = "suc (suc (suc (suc (suc (suc (ten + five))))))";
    let large = (0..3).map(|_| run(large_n)).min().expect("runs");
    let layers: String = (1..=top)
    let lets =
    let lets = String::from_iter((1..300).map(|k| format!("  let o{k} = nx o{} in\n", k - 1)));
    let lets = String::from_iter((1..=n).map(|k| format!("let x{k} = dup x{} in ", k - 1)));
    let line = format!("{PRE}{NUMBERS_AND_PATHS}{text}").lines().count();
    let line = src.lines().count();
    let listed: Vec<&str> = g.waiting.iter().map(|w| &*w.text).collect();
    let listed: Vec<String> = (e.message.found().iter())
    let mut src = format!("{PRE}{BESIDE_A_REPEATED_VARIABLE}");
    let mut src = String::from(
    let mut steps = Vec::new();
    let mut text = format!(
    let mut told = std::collections::BTreeSet::new();
    let mut tree = String::from("z");
    let N : ℕ → ℕ = λ y. {hole} in
    let named = "abbrev even? : ℕ → ℕ → ℕ\neven? x n = x + pow2 n\nabbrev p : Id (even? five 20) (even? five 21)\np = rfl\n";
    let nest = |f: &str, n, x: &str| format!("{}{x}{}", format!("({f} ").repeat(n), ")".repeat(n));
    let nf = with(src, |c| c.normal_form("d"));
    let no_call = format!(
    let note = &c.decls.last().expect("t").notes[0].1;
    let noted = with(&src, |c| {
    let notes = antt_terms::with_large_stack(move |stack| {
    let notes = Vec::from_iter(c.decls.last().expect("t").notes.iter().map(|it| &it.1));
    let number = |n| format!("{}zero{}", "(suc ".repeat(n), ")".repeat(n));
    let o = (first.obligations.iter())
    let o = (open.obligations.iter())
    let o = (owed.obligations.iter())
    let of = "(a : ℕ) → V a → I → (ℕ → ℕ) × ℕ";
    let of = |name: &str| c.decls.iter().find(|d| d.name == name).expect("declared");
    let ok = with(&src(0), pick);
    let on_a_face = "at (λ x. P (g ([ j = 0 ↦ x | j = 1 ↦ m ])) x) n u";
    let on_faces = format!("(n m : ℕ) (e : Path ℕ n m) {face} → P (g (e j)) n");
    let open = [
    let open = decl("openLate");
    let other_side = |t: &str| format!("{e} → P ({t}) n");
    let owed = decl("owedPart");
    let p1 = get("p1");
    let p3 = get("p3");
    let parts = ["Id ℕ x.c x.c", "Id ℕ (g (f x)) (g (f x))", "Id (C ℕ) x i"];
    let pasted = |note: &String| {
    let pick = |c: &Checked| {
    let pj = (c.decls.iter().find(|d| d.name == "pj")).expect("declared");
    let pre = "\
    let program = |first: &str, second: &str| {
    let quoted = Vec::from_iter(note.split('`').skip(3).step_by(2));
    let rows = [
    let rows = [
    let rows = [
    let rows = [
    let rows = Vec::from_iter(
    let rows = |name: &str| {
    let rule = "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub data Fn : (ℕ → ℕ) → Type 0 where\n  fn : (f : ℕ → ℕ) → Fn f\n\n\
    let rules = [
    let run = |s: String| {
    let run = |s: String| {
    let s = format!(
    let s = format!(
    let said = d.errors[0].words();
    let said = e.message.finding();
    let said = e.message.finding();
    let said = e.message.finding();
    let said = e.message.finding();
    let said = e.words();
    let said = match said.split_once("did not finish in ") {
    let said = with(
    let signature = |name: &str, slot: &str, first: &str| {
    let single = format!(
    let small = (0..3).map(|_| run(n)).min().expect("runs");
    let spent = with(src, |c| {
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "abbrev d : (X : Type 1) (F : Type 1 → Type 1) (z : Type 1) → Type 1\n\
    let src = "data Tr : Type 0 where\n  lf : Tr\n  nd : Tr → Tr → Tr\n\nt : Tr\n\
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n";
    let src = chained_lets(0, false).replace(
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
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = src.replace("  let x0 : A → A = λ z. z in\n", "");
    let src = src.to_string();
    let src = |arg: &str| {
    let src = |arg: &str| {
    let src = |lvl: &str| {
    let src = |universe: u32| {
    let statuses = with(&src, |c| {
    let step = |k: usize, n| format!("((x : T) → Eq T (f{} x) ({}))", k + 1, calls(k, n));
    let steps = with(
    let steps = with(&text("vin j a (e.0 a)"), |c| {
    let steps = |pair: &str| {
    let steps = |size: usize| {
    let steps = |sort: &str| {
    let steps = |text| {
    let subtype = format!("(n : ℕ) {face} (h : ℕ [ j = 0 ∨ j = 1 ↦ n ]) → P (g h) n");
    let sum = vec!["pow2 20"; 110].join(" + ");
    let sum = |powers: usize| vec!["pow2 20"; powers].join(" + ");
    let test_of = |src: String| {
    let text = "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\
    let text = "abbrev g : ℕ → ℕ → ℕ\ng x n = x + pow2 n\nabbrev gg : ℕ → ℕ → ℕ\ngg n p = g n 19\n\
    let text = "abbrev num : ℕ → ℕ\nnum zero = zero\nnum (suc n) = suc (num n)\nabbrev p : Id (num (pow2 20)) (pow2 20)\np = rfl\n";
    let text = "abbrev pick : {A : Type 0} → (A → List A) → A → ℕ\npick d a = elim (d a) [ nil ↦ zero | cons _ _ ↦ suc zero ]\n\n\
    let text = "abbrev T : ℕ → ℕ\nT zero = zero\nT (suc n) = suc (T n)\nabbrev T' : ℕ → ℕ\nT' zero = zero\nT' (suc n) = suc (T' n)\n\
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = include_str!(
    let text = |above: &str, composite: &str| {
    let text = |call: &dyn Fn(u32) -> String| {
    let text = |n: u32| {
    let text = |named: &[[String; 3]]| {
    let text = |n| format!("{PAIR_TEST}abbrev t : Unit\nt = {}\n", dups(n));
    let text = |vin: &str| {
    let told = |it: &(_, String)| {
    let top = 68;
    let top = 68;
    let top = format!(
    let tree = format!("(λ z. {tree})");
    let trees: crate::hash::Set<_> = pj.auxiliary.iter().map(|a| (&a.ty, &a.body)).collect();
    let twelve = format!("{}zero{}", "(suc ".repeat(12), ")".repeat(12));
    let two = "abbrev g3 : ℕ → ℕ → ℕ → ℕ\ng3 a b n = b + pow2 n\nabbrev same : (s t : ℕ) → Id (g3 s t 20) (g3 s t 20)\nsame s t = rfl\n\
    let typed = |ty: &str| format!("at (λ x. P (the ({ty}) _) x) n u");
    let u : A = _ in
    let under_a_proof = format!(
    let unread = |x: &str| format!("Id ℕ (g (fF ({x} j))) (g (fF ({x} j)))");
    let unused = block(
    let v : ℕ → B = λ y. _ in
    let w : ℕ → U = λ y. _ in
    let w = |r: &str, t: &str| format!("{e} (r : {r}) (w : {t} → ℕ) → P (w r) n");
    let walked = |depth: usize| {
    let words =
    let written = [
    match k.errors[0].related.as_slice() {
    N (suc zero)
    nd : Fo → Tr
    nil : Forest
    node : Forest → Tree
    os : E → O
    src
    src += &match written {
    two : ℕ → ℕ
    two m = ign (λ i. [ i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. vin j a (honest (e.0 a) b)) true ]) (pick2 m)",
    use antt_terms::store::Limits;
    use antt_terms::syntax::{Ix, Tm};
    use crate::elab::KernelRef;
    use crate::elab::termmap::{NodeMemo, map_term, map_vars, outside_a_task};
    where
    with(&format!("{PRE}t : {each}ℕ\nt = zero\n"), |c| {
    with(&s, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&text("vin j a (honest (e.0 a) b)"), |c| {
    with(&text, |c| {
    with(&text, |c| {
    with(&text, |c| {
    with(&text, |c| {
    with(&text, |c| {
    with(&text, |c| {
    with(&text, |c| {
    with(&text, |c| {
    with(&text, |c| {
    with(src, |c| {
    with(src, |c| {
    zero
    zero
    {first}
    {second}
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
  a : A
  a : P
  a : Q
  a : ℕ
  a : ℕ
  abbrev app2 : {k : ℕ} → ((y : ℕ) → R k → ℕ) → R k → ℕ
  abbrev app2 : {{k : ℕ}} → ((y : ℕ) → R k → ℕ) → ℕ
  abbrev atOpened : ℕ → ℕ
  abbrev atOpenedOp : ℕ → ℕ
  abbrev atRenamedPrefix : ℕ → ℕ
  abbrev dep : ℕ
  abbrev okOpened : ℕ
  abbrev okOpenedOp : ℕ
  abbrev okRenamed : ℕ
  abbrev owedOpened : ℕ
  abbrev owedOpenedOp : ℕ
  abbrev owedRenamed : ℕ
  abbrev owedRenamedOp : ℕ
  abbrev owedSection : ℕ
  abbrev pairP : {n : ℕ} → R (g (f n)) → P n → ℕ
  abbrev test : ℕ
  abbrev test : ℕ
  abbrev test : ℕ
  app2 h = zero
  app2 h r = h zero r
  atOpened (suc k) = zero
  atOpened zero = elim unit as (λ _. ℕ) [ nil ↦ zero | cons _ _ ↦ zero ]
  atOpenedOp (suc k) = zero
  atOpenedOp zero = elim (nil ∙ nil) as (λ _. ℕ) [ nil ↦ zero | cons _ _ ↦ zero ]
  atRenamedPrefix (suc k) = zero
  atRenamedPrefix zero = elim (mul nil nil) as (λ _. ℕ) [ nil ↦ zero | cons _ _ ↦ zero ]
  b : P
  b : Q
  b : ℕ
  b : ℕ
  base : S¹
  base : S¹
  big : Type 1 → Big
  box : (a : A) → Box a
  box : Box s t p q
  c : P
  c : Q
  c : T n
  c : ℕ
  cF (cons t f) = cT t
  cF : Forest → ℕ
  cF nil = zero
  cons : A → List A → List A
  cons : A → List A → List A
  cons : A → List A → List A
  cT (node f) = cF f
  cT : Tree → ℕ
  cw : (n : ℕ) → W n
  d : P
  d : Q
  d : ℕ
  data A : Type 0 where
  data A : Type 0 where
  data A : Type 0 where
  data A : Type 0 where
  data B : Type 0 where
  data B : Type 0 where
  data B : Type 0 where
  data B : Type 0 where
  data E : Type 0 where
  data Fo : Type 0 where
  data Forest : Type 0 where
  data O : Type 0 where
  data Tr : Type 0 where
  data Tree : Type 0 where
  data XA : Type 0 where
  data XB : Type 0 where
  data XC : Type 0 where
  dep = app2 (λ y r. pairP r (mk y)) (mkR (g tt))
  df : ℕ → D
  df : ℕ → D false
  df : ℕ → D false
  dl : (n : ℕ) (i : 𝕀) → D [ i = 0 ↦ df n | i = 1 ↦ df n ]
  dl : (n : ℕ) (i : 𝕀) → D false [ i = 0 ↦ df n | i = 1 ↦ df n ]
  dl : (n : ℕ) (i : 𝕀) → D false [ i = 0 ↦ df n | i = 1 ↦ df n ]
  dm : (c : Bool) (i : 𝕀) → Di false [ i = 0 ↦ dn | i = 1 ↦ ds ]
  dm : (c : Bool) (i : 𝕀) → Di false [ i = 0 ↦ dn | i = 1 ↦ ds ]
  dm : (c : Bool) (i : 𝕀) → Di false [ i = 0 ↦ dn | i = 1 ↦ ds ]
  dn dm : D false
  dn ds : Di false
  dn ds : Di false
  dn ds : Di false
  dt : D true
  dt : D true
  dw : W zero
  fA (a1 y) = λ {{k}}. λ p. idn (fB y (zero , zero) (px (suc zero)))
  fA : A → {{k : ℕ}} → Px k → ℕ
  fA : A → ℕ
  fA : A → ℕ
  fA : ℕ → A → ℕ
  fA a = gC (zero , zero) (px (suc zero))
  fA a = let z : ℕ = zero in gC (z , zero) (px (suc zero))
  fA a0 = λ {{k}}. λ p. zero
  fA m a = gC (m , zero) (px (suc zero))
  fB : B → {{n : ℕ}} → T n → Px n → ℕ
  fB : B → ℕ
  fB : B → ℕ
  fB : B → ℕ
  fB b = zero
  fB b = zero
  fB b = zero
  fB b p q = zero
  five : Five x y z u v
  fst : ℕ
  go (suc n) = add (go n) (go n)
  go : ℕ → ℕ
  go zero = suc zero
  h : P (λ i. [ i = 0 ↦ true ]) → ℕ → ℕ
  h : P (λ i. [ i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. vin j a (honest (e.0 a) b)) true ]) → ℕ → ℕ
  h : Q (λ i. [ i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. vin j a (honest (e.0 a) b)) true ]) → ℕ
  h : T0 (λ i. [ i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. vin j a (honest (e.0 a) b)) true ]) → K (pick (box zero) zero) → ℕ
  h : ℕ → ℕ
  h = λ (x : P (λ i. [ i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. vin j a (honest (e.0 a) b)) true ])). x
  h x = zero
  h x m = m
  h x m = m
  h x y = zero
  ha (a0 k) = k
  ha (ap k i) = k
  ha : XA → ℕ
  hb (b0 x) = ha x
  hb (bq k i j) = k
  hb : XB → ℕ
  hc (c0 y) = hb y
  hc (cp k i) = suc k
  hc : XC → ℕ
  holds : Holds s t m x
  ign : ((i : 𝕀) → [ i = 0 ] → Bool) → ℕ → ℕ
  ign f m = m
  inE : E n
  inE : E t
  inE2 : E2 t n
  inE3 : E3 n A
  inEn : En n
  inEn : En n
  infixr 5 ◌∙◌
  infixr 5 ◌⊲◌
  infixr 5 ◌▹◌
  is : (n : ℕ) → Is n
  isZero : IsZero zero
  isZero : IsZero zero
  it : Sing n
  it : Sing n
  it : Sing n
  it : Sing X x
  later (λ y. app (λ (z : P (ignY y (λ i. [ i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. {vin}) true ]) (ignPn w20 q))). zero)) zero
  leaf : T
  leaf : ℕ → T
  leaf : ℕ → T
  let p : ℕ = F y in let q : ℕ = F y in let e : Same (g {pair}) (g {pair}) = ok in a
  let w1 : ℕ = k in
  let x0 : A → A = λ z. z in
  lf : Tr
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  loop : Path ℕ a a
  lu : LU
  lw : LW
  map : {X : Type 0} → X → X
  merid : (b : Bool) (i : 𝕀) → Susp [ i = 0 ↦ north | i = 1 ↦ south ]
  merid : (b : Bool) (i : 𝕀) → Susp [ i = 0 ↦ north | i = 1 ↦ south ]
  merid : (b : Bool) (i : 𝕀) → Susp [ i = 0 ↦ north | i = 1 ↦ south ]
  mk : (n : ℕ) → P n
  mk : (n : ℕ) → P n
  mk : idT ℕ → U
  mk : P t
  mk : W
  mk : Wrap n
  mk : Wrap n
  mkP : P n
  mkPT : (X : Type 0) → PT X
  mkPT : (X : Type 0) → PT X
  mkR : (n : ℕ) → R n
  mkR : (n : ℕ) → R n
  mkW : Wd
  nd : Tr → Tr → Tr
  nil : List A
  nil : List A
  nil : List A
  node : T → T → T
  node : T → T → T
  node : T → T → T
  north south : Susp
  north south : Susp
  north south : Susp
  np : (x : N) (i : 𝕀) → N [ i = 0 ↦ ns x | i = 1 ↦ x ]
  ns : N → N
  nz : N
  okOpened = elim (unit {X = ℕ}) [ nil ↦ zero | cons _ _ ↦ zero ]
  okOpenedOp = elim (◌∙◌ {X = ℕ} nil nil) [ nil ↦ zero | cons _ _ ↦ zero ]
  okRenamed = elim (◌⋆◌ {X = ℕ} (one {X = ℕ}) nil) [ nil ↦ zero | cons _ _ ↦ zero ]
  on : Bit
  on : Bit2
  one : One x
  open M use ◌∙◌ as mul
  open M use ◌∙◌ as ◌⋆◌, unit as one
  open M use ◌∙◌, unit
  owedOpened = elim unit [ nil ↦ zero | cons _ _ ↦ zero ]
  owedOpenedOp = elim (nil ∙ nil) [ nil ↦ zero | cons _ _ ↦ zero ]
  owedRenamed = elim one [ nil ↦ zero | cons _ _ ↦ zero ]
  owedRenamedOp = elim (nil ⋆ nil) [ nil ↦ zero | cons _ _ ↦ zero ]
  owedSection = let f = (◌⋆ nil) in zero
  p : (w : Vc n) (i : 𝕀) → T n [ i = 0 ↦ c | i = 1 ↦ c ]
  packI : (k : ℕ) {{X : Type 0}} → X → PackI X
  packL : (k : ℕ) {{X : Type 0}} → X → X → PackL
  pair : A → B → Pair A B
  pairP r p = zero
  pick : (n : ℕ) {Y : Type 0} → List Y
  pt : ℕ → I2
  pw : (i : 𝕀) → W zero [ i = 0 ↦ cw zero | i = 1 ↦ dw ]
  px : (n : ℕ) → Px n
  q : (n : ℕ) → (p : T n) → Q n p
  same : Same a a
  seg : (n : ℕ) (i : 𝕀) → I2 [ i = 0 ↦ pt n | i = 1 ↦ pt n ]
  sf (fc t f) n = st t n + sf f n
  sf : Fo → ℕ → ℕ
  sf fn n = n
  snd : ℕ
  st (nd f) (suc (suc n)) = suc (st (nd f) n) + go (sf f n)
  st (nd f) (suc zero) = suc (sf f zero)
  st (nd f) zero = sf f zero
  st : Tr → ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  t : E → {sig}
  t ez A f e k a =
  T0 : ((i : 𝕀) → [ i = 0 ] → Bool) → Type 0
  T0 f = ℕ
  tag : (n : ℕ) → Tag n
  tag : {{n : ℕ}} → IsZero n → Tagged
  tagF : {{n : ℕ}} → IsZero n → Fam n → Tagged
  tagL : (k : ℕ) {{n : ℕ}} → IsZero n → Fam n → Tagged
  tagQ : (k : ℕ) {{n : ℕ}} → IsZero n → TagQ (Fam n)
  test =
  test =
  test =
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  tt : Unit
  tt : Unit
  u (os x) A f e k a = t x A f e k a
  u : O → {sig}
  unit : {X : Type 0} → List X
  vcons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)
  vcons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)
  vnil : Vec A zero
  vnil : Vec A zero
  vs : (m : ℕ) → Vc m → Vc (suc m)
  vz : Vc zero
  where
  wrap : Sing A x
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  ◌∙◌ : {X : Type 0} → List X → List X → List X
  ◌⊲◌ : ℕ → {{n : ℕ}} → IsZero n × Fam n → Tagged
  ◌▹◌ : {{n : ℕ}} → IsZero n → Fam n → Tagged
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
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
-- `on` is both Bit's and Bit2's: the shared name is the reason given
-- waits, goes on at ℕ, and is then found false: the later argument makes F := λ n. Bool
// ---- chained solutions are shared (spec §5.7) --------------------
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! a solution arrives keeps the declaration out of the kernel too.
//! and the comparisons that waited on it; a comparison that had to wait and turns out false once
//! become metavariables; the unifier (rule by rule in antt's `tests/unifier_rules.rs`) solves
//! ends undetermined is not given to the kernel but reported, with its origin, its closed type
//! Metavariables (spec §5): omitted implicit arguments, omitted level arguments and `_`
//! the ones the constraints determine and the declaration is then zonked and admitted; one that
/// "computed as far as they go, …". In the first three texts, which have index equations and whose faces want different values, that clause was being lost while
/// "give that field", "give the implicit field … in full,") share one tail. (The last two are drawn by an `unfold … in`,
/// ([`KERNEL_ONLY_PRE`]); in its twin it is right.
/// (`conv.rs` "The unfolding regime") can change an ELABORATION verdict — made by
/// (`MetaCxt::zonk_spelled_as_with_aux`). One left folded, `?m x̄`, names every variable in scope, and
/// (a record with no field) conversion compares nothing — `g (f a)` is `g tt` whatever `a` is — so
/// (a type with a path constructor).
/// (Guards against a read-back with nothing assumed.)
/// (which would be "a split none of whose clauses holds") — every read-back in `fresh` runs under
/// (§4.12), so each function, closed, and each clause body with a `where` block go to the in-task
/// [`crate::elab::seen::Seen::derived_read`] notes a look at the sort's row and at no other, for a sort that has a derived entry and for one that has none
/// `(φ : 𝔽) → [φ] → …`) before a later interval/cofibration binder of the context: read-back in
/// `?F` and false once it is solved — reported as `BoundaryMismatch` at the λ's body, exactly as the same
/// `?g := λ y. c y y`, and `?m := ?g (?g (… z))`, n deep: a graph of some n nodes and a tree of 2ⁿ, beside a variable `u` that it does not name.
/// `_` never stands for a dimension, a cofibration or a proof (spec §5.2): at a dimension
/// `_` where a type is expected of it is a metavariable like an omitted implicit (and is solved
/// `app2 (λ x. id x) zero` the type argument of `id` is solved to app2's `?A` while that is still
/// `D (λ y. c y)` — one head, the optimistic attempt fails on `(?p).0 ≡ c y` (nothing is solved
/// `D ?b` and checked against `D big`: one head, so the spines are tried first — and the
/// `D big` — 1,268 elaboration and 1,283 kernel steps, the shape an earlier change
/// `F y` is a long value that the solution of the last implicit argument names twice. It costs no more than once.
/// `first`: an eliminator's cases decide the blank, and to look for `n` in the first comparison's other side would take 2 ^ 30 steps. `last`: the share is spent on
/// `fresh` numbers the type's own bound variable after ALL of the context's, so it must run in
/// `g := λ c x. c` from that restricted instance: the declaration is admitted by an accident of
/// `g3` drops its first argument, so of `same _ _` it is the second blank that matters.
/// `inside` under a `mod _` whose header leaves out something that is solved late. (Its `let` has a function read the header for itself.)
/// `let` has a pattern spine and is solved: `let y : ℕ = suc x in const x y` is admitted.
/// `let` lines in either order — nor in a chain of three (`u` needs `v` solved, `v` needs `w`),
/// `M` may not name `j`, which stands only under a blank. The normal form of its type has 2 ^ 16 parts, and the first tells what to do: wait for a blank whose type refuses a
/// `N := λ y. zero` where `λ y. y` is as good. So the placeholder stays undetermined; each
/// `n` chained `let`s of functions, each applying the one before to two arguments, then one `e xₙ ∙ e xₙ`, whose three implicit
/// `N`'s body, `wrap` what `F1`'s type wraps `N y` in, `k` the implicit argument written at `app2`.
/// `p = rfl` at a false equation of two large numbers.
/// `Path ℕ (g (p2 r)) (g (p2 r))`, which waits for `g`, so a metavariable stands for `s`; in an attempt
/// `session::compared_tests`.)
/// `Sing big`, where the metavariable meets `big` still FOLDED and records it so, `big` never
/// `Small (suc zero)` gives up on `?n`, unfolds `Small` cheaply and solves `?n` — that
/// `T' (ten + pow2 20)`, unfolded, are each a call of `◌+◌` with an eliminator waiting on it. That attempt fails, and both are costly.
/// `λ n. rfl`'s comparison solves at depth 1). The two types are read back in the comparison's own context: no invariant breaks.
/// `𝕀`, is rejected at its declaration — §4.11); and a type whose sort is wholly undetermined is a
/// a `_` in it or its variable's type (`dv`) is settled later — as a type, a pretype, under a
/// A `let` that stands where no type is expected hands back its body's type as the value it is.
/// A `let`-bound entry is not abstracted over (elaboration-zoo's rule), so a metavariable under a
/// A `where`-bound function's type is admitted as its VALUE read back, which has lost what
/// A binder whose TYPE binds an interval or cofibration variable (`(k : 𝕀) → A k`,
/// A blank is looked for in the two terms, not in their print: a name may hold a `?` (`even?`).
/// A blank may stand in a binder's type and in the type of a later blank.
/// A blank that is itself the function is solved where that is forced, as its η-expansion is.
/// A blank that is solved by a function and applied further is written with no redex, which the kernel would not infer.
/// A blank under a λ that is applied to a variable which a hypothesis names is solved, if the other side uses neither that variable nor the hypothesis.
/// A blank whose context names it has one number.
/// A block member's clause that calls the member two constructors deep, through the course-of-values
/// A boundary refusal at a λ points at the λ's written body, however many binders the λ has: those that it names are in scope there, so the face and
/// A chain of aliases, `D1 n = D2 n = … = E2 (big sixteen k) n`, has a large neighbor before the implicit argument. `D1 (suc ?n)` against `D1 (suc zero)` finds `?n`
/// A chain of blanks `?ₖ := ?ₖ₊₁ → ?ₖ₊₁`, solved from either end, is a tree of 2ⁿ nodes and is written as a graph.
/// A chain of definitions hands `{x}` down between two large numbers. Left out, it costs no more than written: neither number is counted out for want of it.
/// A check that waits (spec §4.5) in a case of a `mutual` function. The case is shared with the siblings, so a metavariable made in it leaves the
/// A comparison that had to wait (here `?F zero ≟ ℕ`: `zero` is not a variable, so nothing is
/// A constructor checked against a type that is not yet known BENEATH a Π it is η-expanded
/// A definition by constructor-pattern clauses goes through the clause compiler; an omitted
/// A definition is not injective in its levels, so two calls at levels that are not yet equal are unfolded. `F {ℓ} n` counts the leaves of a tree of 2ⁿ leaves at level ℓ, and nothing
/// A field of a blank that nothing decides gets a note that says what to write; a blank that is no field does not.
/// A function by clauses is spelled with the implicit solutions that are not worth a definition written out
/// A function that is found under an eliminator is written with no λ round it, as a blank and as an instance.
/// A function, a data type and a record, each called `inside`.
/// A hole that such a case's faces wait for, here in the point's clause: the comparison with the faces waits, at the case's body, and so does what stands for the
/// A level that is open elsewhere in the declaration unfolds nothing.
/// A long literal's lengths (`cons {n = ?nᵢ} …` with `?nᵢ := suc ?nᵢ₊₁`): the kernel admits each `suc` once.
/// A metavariable at a one-element type is solved by that element whatever ORDER the table holds
/// A metavariable created INSIDE a face is a partial element (its closed type binds the branch's
/// A metavariable whose expected type mentions a partial element WRITTEN UNDER THE FACE (a
/// A metavariable η-split and then refused beneath a failed attempt: `mk _` against
/// A mismatch beneath twenty blanks is told as a mismatch, in steps that do not double with each blank: until the next solution,
/// a mismatch not involving a metavariable is still an error, located as before.
/// A path constructor's case that one clause makes, or one case of an `elim` expression, is refused, where it misses a face, at its body and not at the whole
/// A question closed over a `let`'s written type still reaches the kernel. The kept annotation names `q`, typed by the last of twenty
/// A question that is kept for the declaration's end is closed over a `let`'s written type, and over the whole that a tuple `let` binds
/// A question that is kept for the declaration's end is closed over the `let`s in scope as they were elaborated, not as their values
/// a record's field (never after the projection function's name), and with the operator written
/// A refusal at the step limit does not offer as a possible cause what is found at once, and it shows the two types with what was found:
/// A rule may be a constructor, but not one that shares its name: which is called is not known.
/// A signature that leaves a binder's type to later binders costs under three times the written one, whichever blank is solved first.
/// A solution as large with no `let` in scope: the user has no shorter way to write it, and nothing is said.
/// A solution that has to be computed to be written is remarked on where that took much of a dear elaboration.
/// A term pass outside any task refuses a term too deep for the thread's stack with the stack
/// A typed λ binder's annotation is compared with the domain by value and dropped, so it goes to
/// A variable out of scope beneath such an argument is not a failure either: a value exists (the
/// about what writing it does. `R` is three records deep, four fields each.
/// advice fits: the two calls are equal by the commutativity of `◌+◌`, which a lemma can say.
/// after the head when no explicit argument comes before it, after those that do, after `.f` for
/// against (`app suc` with `app : {F : ℕ → Type 0} → ((n : ℕ) → F n) → F zero`: after the
/// against `C y`.
/// against a flexible goal anywhere else, so `F := λ n. ℕ` and the term is admitted; one of a
/// already. Nothing is added then. (The text of fixtures/surface/reject/hits/BoundaryRefusalTooLargeToPrint.)
/// An implicit argument solved to a variable and compared with that variable at a record type is
/// An instance argument of the rule is an explicit one of the definition, which writes it.
/// An omitted implicit argument is a metavariable, and unification determines it: `id (suc zero)`
/// An omitted implicit constructor FIELD is a metavariable too (spec §4.5): `{n}` of `tag` is
/// answer is a located `CannotInfer` naming the metavariable — never the kernel's refusal of a
/// antt rebuilt the case around the required value. The last two have no equation. In all five the clause stands, found and required the
/// application's boundary fires there, and the unifier meets `?g c a2 ≡ c` — a pattern — and solves
/// application's undetermined metavariable): each order is admitted.
/// are refused where the words say so. The three ways a refusal leads into the edit ("give it",
/// argument it is refused cleanly, saying so (an implicit `{i : 𝕀}`, the other way `_` could meet
/// argument: huge to write out, which was the next test tried, and equal to conversion in a few steps.
/// arguments may cost at most 10× the time.
/// arguments under an inserted implicit — so that the declaration IS zonked — must not walk to
/// as data.
/// At a limit a note names the rule that is called often and whose type writes a function out over its implicit arguments.
/// At a limit a note tells of a long chain of `let`s that state no type.
/// at every leaf, and — with a record-valued argument nested in its spines — at every leaf of that:
/// attempt FAILS, because the metavariable is met inside it, where nothing is recorded. The pair
/// because the comparison that postponed it had already returned.
/// binder the goal is `?F n`): a constructor of a plain data type says its type there, as it does
/// blank's universe, so "the value written here is the right one" would be false. In the second the equations are taken in front of the cube, and the two values are plain.
/// body, and is refused at the first of them, whole. (What the message quotes need not fit at the body: the first text's case is quoted as a function of
/// both binders. It quotes the two sides at the further binders, so that on that face each has the type of the place. Past a
/// both sides unfolded layer by layer down to `A`, a price that grows with `G`'s depth (24
/// broke an invariant of the kernel's, and a plain refusal became an internal error. In the second a `_` of a sibling clause stands on a face: the rebuilt case
/// cannot tell an attempt's own fallback from a later sibling judgment, so there the hint can
/// case meanwhile, at its clause. The goal lists
/// chain is linear: ≈71 elaboration steps per `id`. Pinned: both depths admitted far under a
/// clause's body, which is closed at its end.)
/// clause's variable and under a `let`.
/// clause. The clause's variables are in scope at the body, and a hole there shows the goal; a whole clause is no place for a term.
/// closed over that telescope and no more. (Guards against closing over every bound entry: `λ x. (0, 0)` for `(0, 0)`. So `no-call`, a right text, was
/// Companion of the previous test: the same program WITHOUT the shared head `H` around the two
/// compares the two boundaries under `r = 0`. That the previous program's verdict
/// comparison `H r (kdef g (p2 r) s r) ≡ H r (s r)` fails its attempt (`kdef …` against the
/// comparison comes back. (Each is a sum of its own: one that came again would be found computed.) Small ones leave the
/// comparison returns —, and the limit is met later, in `K zero` against `K2 (suc zero)`,
/// comparison — costing what the same program costs with the level written — instead of having
/// completion is admitted when written; and the same program with `suc` in place of `g (f ·)`,
/// constraint is met: `[ i = 0 ↦ id {0} true | i = 1 ↦ false ]` with `id`'s type argument omitted
/// construction, no instance in any library: the placeholder `g`'s
/// conversion remembers each optimistic attempt that failed. (Without that memory each
/// definition (`s2`).
/// definitions, which the two types show by their names, so that the message has room. (What is said where it has none:
/// depends on `H`'s presence is a path dependence.
/// determined by the later field `IsZero n` (§4.11), and left unsolved when that field is `_`.
/// differs as written, and that attempt is the first to fail. The mistake is in the third. `2 + 3` and `3 + 2`: as first built, the
/// doubling `let`s, and holds a system whose second face evaluation drops. In the bad text only the kernel refuses that face
/// Each binder's type writes a level that was left to inference, and each later blank has it in its context.
/// Each of `texts` is the binders of a function into `ℕ`, the names that its clause gives them, and its right side.
/// Each of the first arguments of `M` is a sum on one side and the same sum commuted on the other: an attempt fails on each, and each
/// Each row is a blank beside a repeated variable that is forced, though a type or a side may be spelled with what it does not depend on.
/// elaborates to `id {0} {ℕ} (suc zero)` — the type argument from the explicit argument's type,
/// elaborator's zonk passes at all is the next test's to pin.)
/// else their definition is named, where the message keeps its end with that. The data has both calls. In each text the two calls stand under two
/// end points are `xₙ`; `written`: they are written.
/// equal: the first such pair whose comparison a second run cannot finish, the expected side first. The two are in
/// evaluation drops; so the signature as elaborated goes to the in-task kernel first, and what only
/// face alone. In the first text the family is ℕ on one face and ℕ → ℕ on the other, and a case rebuilt around `0` is ill-typed: held against the other face it
/// field comes before it; after the explicit fields that do; and with the constructor written
/// first repaired and the lazy retry now avoids by construction.
/// first when it is an operator applied in operator form, in either position. The advised edits
/// first when the application is in operator form. Each edit, written out, is admitted. (What draws the refusal is a
/// fixture meets the step limit of ten million.)
/// for an argument does (the next test): straight after the constructor's name when no explicit
/// for conversion. `g A a` is inferred at `G {?ℓ'} A`, ?ℓ' solved to ℓ by `A`'s check
/// for itself (a constructor takes no level arguments, so: put it where its type is known), a part
/// Forced solutions only, also where conversion does not look. Beneath an argument of type `Unit`
/// found equal without comparing fields, so leaving it implicit, however often it occurs, costs
/// Full-mode offer, and is the regression test of the split-then-refuse road.)
/// gave it a value, from a term that nobody wrote, and a refusal of that came first. The third and fourth are those two with index equations, where antt did rebuild
/// gave up is not the one the budget went to. (Within ONE elaborator comparison the unifier
/// here `?f := λ z. node z z` (from `arg`'s type), and the `elim`'s goal, zonked for the
/// here: 241 steps against 144).
/// holds the function's eliminator under binders that it does not use. So the kernel takes as many steps as for the same
/// hundred steps. Linear with the gate reading `glued`'s notion of one head — and
/// hypothesis as a proof binder, spec §5.8), so it is solved under that face, where its
/// implicit `k` is `g tt`), and waiting lets another constraint find it.
/// implicit before its universe level is known (the chain's level is determined last). The
/// implicit in a clause body is solved before the compiler's kernel pre-check and confirmation
/// In `id id … id pt` the universe of each `id`'s implicit argument waits for each later `id`. What only waits again costs nothing by the size of the argument's type.
/// In a `mutual` function block the zonk inlines the `where`-bound functions and admits none
/// in it as in a signature (`u`) at the top level, in a clause body, in a `where` body, and — asked at the horizon because
/// inferred from it) and turns out FALSE once `?F` is solved from a later argument is a definite
/// inside an attempt), both sides are unfolded a layer, and under `y` the unifier meets the same
/// involved (pairwise-distinct subtrees, so the record cannot shorten them). Written or inferred, the limit error carries no hint: the argument comparison that
/// is `y`'s own type, which has to be written where no `x` is in scope.
/// is admitted, as is the same application under a plain interval binder.
/// is reported and the body is not elaborated against it.
/// is solved while `?P` is still open (a non-pattern `?P tt ≡ Bool` keeps it so), so `?a`'s
/// is then unfolded ONE layer and judged again lazily: `Sing ?b` against
/// it answers "no" as every unsolved metavariable does; `H` is opened, `g` is found, and the declaration is admitted.
/// it as an obligation, and once `?A := ℕ` arrives from `zero`, `id`'s level is determined too and
/// It does not read the type back and evaluate it again at every `let` of the chain, since a value
/// it in: here `u`'s type `A` becomes `Top {0} (HT record {})`, a record with no field, only once
/// it quoted the λs, and a further sentence, "In plain terms: …", said the same again). Nothing is offered: antt rebuilds no case to see whether
/// itself. (Read back from its value it is 2¹⁹ copies of `k` or more, and the fixture meets the step limit.)
/// just before, and meets the signature's `G {ℓ} A`: the two interned level vectors differ, but
/// kernel first, the functions still folded. What only the kernel refuses ([`KERNEL_ONLY_PRE`]) is
/// kernel, substitutes it along a 34-deep spine — each β-reduct `node a a` SHARING `a`, so the
/// Kovács's `idTest` — `id id … id zero`, `id {ℓ} : {A : Type ℓ} → A → A` — solves every
/// Kovács's `pairTest` shape: each `dup`'s implicit is solved to `Pair` of the previous one's, twice. Written as a tree, the term doubles at each level.
/// like one); where nothing says its type it cannot stand.
/// limit's error, instead of overflowing the stack, which aborts the process.
/// located "not yet determined", not "expected a type".
/// look is made before it.
/// made (the argument `zero`), not listed among undetermined metavariables — and never dropped
/// Many blanks that stand as types do not take the words from a refusal.
/// member's own arguments out of its telescope. The place that is kept for the check is such a metavariable, and what the check gives is
/// memo, and has a `where` block: the recorded body is asked about in the leaf's own context, where
/// memory limit inside the comparison, and so does the trial, which computes the same.
/// mention `y`, and refuses — having solved `?p` on the way. The program is simply ill-typed and
/// metavariable it is a part of) and such a part's level. Each carries one place. (What draws the refusal is the end of a clause, for a level,
/// metavariable.
/// Metavariables created under binders (closed over the context `x y`) are solved through their
/// mismatch at the obligation's site (`k (λ x. tt) _`) — not leaving it to
/// mismatch: the declaration is REJECTED with `TypeMismatch` located where that comparison was
/// mistake is when `F` is learned first (the waiting constraint keeps the kind its comparison
/// must be reported so, with a located error and no panic. (It guards against a stale neutral carried past such a refusal by the since-removed
/// name cannot and says THAT, not "?F n is not a data type"); a constant constructor
/// nesting 6 of a two-field Σ takes over 10 M steps, where the level written costs a few
/// neutral `s r`), the fallback unfolds `H`, whose tube restricts to `r = 0`, the path
/// No blank in the type of `M` can be pruned at first. In `behind` and `later` the pair has to wake when `e` is solved, which shows `z` whole. In `helper` it needs the last tries.
/// nothing, and so is the kernel's check after it.
/// number".) Written out as successors, the first numeral alone is longer than a print may be. So the two prints were cut alike, and
/// obligation is asked of the folded terms — the kernel types a folded solution from its recorded
/// of `tagF`, `tagL`, `◌▹◌` and `◌⊲◌`, written out, are admitted; braces straight after the name
/// of a refined metavariable (named by the part's own description, with the edit of the
/// Of a rule of another file nothing is given to paste: the names here may mean something else there.
/// of its FULL zonk, because the solved metavariables it reaches have recorded types naming a
/// on both sides never opens `H`, and leaves `g` undetermined.
/// On this text the attempt fails all the same, because a term waits for its type: `s`'s type is compared with
/// once, however many parts and questions repeat it. A question that is kept with its answer counts besides.
/// one before. (Read back from its value, the twentieth is 2¹⁹ copies of the first, and the fixture meets the step limit.)
/// one constraint, `?g c (p2 @ r) ≡ c`, is not a pattern and waits. Without looking through, the
/// One definition met at two level vectors the elaborator already knows to be equal is ONE head
/// or an `unfold … in`, whose words hold the place.)
/// outside it determines the level. Written, the two calls are equal at sight; omitted, the limit stops the count, and the two types that are shown hold the level that is open.
/// own signature (`t5`) — whether it stands under a type family that computes (`P`), under one
/// pair for real: it η-splits `?p` into a pair of fresh metavariables, finds the first cannot
/// parametrized type refines the goal to its data type and goes on (a shared
/// path applications — `Unsolved`: nothing but `H`'s fallback
/// pattern nothing is applied.
/// peeled past its arity is the arity mismatch it is.
/// Plans of one tree give one auxiliary definition, however each shares its nodes.
/// proofs of its index equations.)
/// pruning, or prune one that stands whole.
/// read back (spec §4.4): twenty `let`s, each the sum of the one before with itself, cost about a hundred steps each and not twice the
/// read, and however much is read before them.
/// read-back.)
/// recorded type is headed by an unsolved metavariable — unfit, watching nothing. When `?M`'s
/// refusal reads as it did, and the run that looks for such an attempt ends by itself.
/// refusal showed those two, and advised a lemma. `ign 1 (pow2 20)` and `ign 2 (pow2 20)`, for an `ign` that drops its first
/// refused as `ExpectedFunction`, and `a-sibling-call` ended the run: "projection from a non-record".)
/// report: `2 ^ 20 + 2731 ≡ 2 ^ 20 + 2730` by `refl` was stopped at the limit, "which reads like a slow proof and not like a wrong
/// retry compared normal forms, so `big` was unfolded to its 320-constructor numeral first and
/// returned is retired. Here the domain `Small (suc ?n)` against
/// right way round.
/// row for what a header or a look-up leaves out, and no note beside a hole.
/// runs to a fixed point, so `u` is not reported unsolved at a one-element type, with the two
/// see the (zonked) clauses, and the definition is admitted.
/// sends two glued applications of one head to the regime before the fields must count a pair
/// small limit, and depth 40 costs under twice depth 24's steps. (That the step limit bounds the
/// So too beneath a later argument's match, in a `mutual` block, and where the comparison was decided late. A case that several clauses make has no one
/// So too in a `mutual` block.
/// So too of a `do` block's binds, but not of binds that name no other's variable.
/// Solutions that nest 4,096 coercions along one line of 256 parameters: the line is written out for each, and that counts as the task's memory,
/// solved by the value of the `let`, as a graph.
/// sort obligation of each solution ("universe of the solution ≡ ?ℓₖ") was once asked
/// spine whose head is not a metavariable are remembered. Processor time, least of three: 4× the
/// spines: `const x y` with both type arguments omitted is admitted.
/// steps for the two calls that hold the mistake. Larger ones use the run's steps up, and the pair at which they ended is not shown.
/// still name an innocent implicit — which is why it says "a possible cause".)
/// system live only there): closing its type must not evaluate that system outside the face
/// test, in its first form, pinned that the limit FIRES there). Now the
/// text with the argument written: 249, where it is 266 with `{A}` of the first `id` left folded in `h`.
/// that is a graph reads back as a tree: 344,458 elaboration steps here against 49,546. What is left
/// that is a variable (`Q`), or under an EARLIER function of the block that ignores its argument
/// that is one head only by levels decided equal, or such a pair goes fieldwise, meets the regime
/// that term lives; a well-typed one is admitted.
/// The body's value is too large to be shown, so the sentence in plain terms would have the one term, what the case must be; and the refusal quotes that
/// the calls no longer fit.
/// the cases of `dear`, and the last try finds the blank beside the repeated variable.
/// the clause alone, which holds the body: to list both would say one thing twice, and a printed goal shows five texts at most.
/// the clause's body, where the refusal stands. So the refusal quotes the two sides at those arguments, in the clause's own variables (formerly
/// the declaration is admitted (as it is when the arguments happen to be met the other way).
/// The edit a refusal offers for an omitted implicit argument says where its braces go: straight
/// The edit for an omitted implicit FIELD of a constructor says where its braces go, as the one
/// the first `rfl` of the last line, whose comparison waits for `F`, which the second one solves.
/// The first factor is stuck on the list at each field in each case, where the cases of `after` go on for long; the second is inverted at sight. A form and a clause are read twice.
/// The first part forces the list. Behind it stand 2 ^ 12 stuck types, whose cases are dear.
/// the full read-back context, not a prefix of it. (Guards against a panic in
/// the head from every one of its n `App` nodes (65,536 arguments 6.7 s, 262,144 of them 115 s
/// the hypotheses already placed, never under a weaker theory than the value's own.
/// the in-task kernel as elaborated: what only the kernel refuses ([`KERNEL_ONLY_PRE`]) is refused
/// The in-task kernel is given a metavariable's type as it stands. Here `?A : Type ?ℓ`, and `?ℓ` is solved by `ℕ` before `Big` is
/// the kernel refuses ([`KERNEL_ONLY_PRE`]) is refused there as it is in a declaration's
/// the kernel's admission of the whole declaration. The `Type 0` twin is admitted.
/// the level from that type's universe — and the zonked term is admitted by the kernel.
/// The next clause's face fills `g`, so the call is served late, without the argument in which `_` stays open.
/// the occurrence `?N y` in `g (f (?N y))` is not rigid: pruning `y` from `?N` is not forced, and
/// The one corner where letting conversion's optimistic attempt look through definitions
/// The other side is `n`, or names `n` on a face, though it may be written without: both `n` and `x` fit, so the blank stays open. Written out, either term is admitted.
/// The outcome does not depend on the order in which metavariables happen to be solved: in
/// The part at which two long types differ is found beside an open blank, under many binders.
/// the pass has solved `v`'s placeholder (at `Unit`), which the table numbers after it; the pass
/// The program of [`nothing_is_pruned_where_conversion_does_not_look`]: `hole` is what stands for
/// The question that forces the list is not small. What stands behind it, in another comparison or in the same, takes 2 ^ 26 steps as long as the list is open.
/// the refusal fell back on the types as they stood when the comparison began: `Id {?ℓ1} ?1 ?2 ?2`, and no word on a difference.
/// the required value would mend this one.
/// The room for two long calls is what the WHOLE message leaves, with all that it says before the comparison. The two types grow here, by a definition's name, until
/// The run that prints a stopped comparison's types once more can find itself inside a constraint that a solution has set going again,
/// The same at a RECORD type: the gate that
/// The same chain under a definition by clauses, whose check of the clauses reads it too.
/// The same of an `unfold … in`.
/// The same on the TYPE path (`step_tp`): the pair met under `y` is a domain type `(?p).0`
/// The same refusal for three more origins: a level in the type a constructor states
/// The same through a BOUNDARY obligation: a λ's endpoint against a path type's, postponed on
/// The same, with both argument orders side by side (a type argument that is itself another
/// The signature is settled before the body (spec §5.7): a metavariable left in the signature
/// The solution is forced, and the kernel checks the result.
/// the solution recorded as that numeral, which the kernel then computed out again to match
/// The surface form of the concern `tests/unify.rs` pins at unit level: `?M : Type 1` is solved unchecked to `Zv ?a ?y`; `?a : ?P tt`
/// The text of the tests above.
/// The three end points that the user would write as `xₙ` are, written out, λs over trees of 2ⁿ applications. Left out, they cost about what they cost written. A `_` is
/// The true equation of the test before last, with steps enough and little memory: the first run stops at the
/// The tuple needs `M`, and `M` needs `x` pruned of `j`. That is done wherever the occurrence that forces it stands beside a field of `x` and an occurrence that conversion does not
/// the two terms in the message can be pasted at the place.
/// The types of `r` and `w` are small graphs that name `n` only where a call drops it. Written as trees they have 2 ^ 16 leaves.
/// the unifier decides them equal without solving anything, so the pair takes the folded spine
/// the words and, as data, on the error.
/// then refused in an argument a used function ignores and in an unused function, as in a single
/// then-open level, and the full zonk of a chain of solutions each naming the next twice is a
/// To form the sentence in plain terms leaves alone what the refusal left for the session to work out after the task: the clause in front of the message,
/// To look for `n` in the other side takes 2 ^ 30 steps, so `left_open` ends at the limit, which says so. In the block the second signature decides the blank of the header, and no
/// tree of 2ⁿ nodes: depth 20 took 9.4 M elaboration steps, depth 21 met the default limit (this
/// tried for `?A`. The kernel reads `?ℓ` through and refuses, but writes it as it finds it. What the reader sees has the solution in its place.
/// Two arguments that are one value are equal without a look at their type, which may be dear to compute.
/// Two calls are unfolded, and a large sum is counted out, for want of `{x}`: the report has a row for it, and a note says what to write. There is no
/// Two calls that together take more than 600 bytes are quoted where every surface shows each whole and the message keeps its end;
/// Two refusals with index equations that get no sentence in plain terms. In the first a blank is still open in a face's value: the cause is the
/// type, reading its level through the task's level solutions — and the
/// under no name, as they were elaborated (spec §4.4). Either names the last of twenty `let`s, each the sum of the one before with
/// undetermined that follows walked that tree (depth 28 took 9 s at `--step-limit 1000`, 34 did not return); per node, it is
/// unfolded at all (under 200 elaboration and 200 kernel steps — the assertion below). History: once, the
/// universe obligation re-runs, the folded inference cannot type `?a`'s position and nothing
/// universe; a type under a disjunctive cofibration) and is not, the
/// unknown, so the universe of the solution cannot be read off at that moment — the unifier keeps
/// until that decision. In the fifth, with equations too, it said "with `0` written instead this case is admitted", and `0` written there is refused.
/// What a metavariable met after a FAILED attempt is solved against. `mk zero` is inferred at
/// What a refusal at `steps` steps says of the declaration `name` of `{PRE}{NUMBERS_AND_PATHS}{text}`, and the two calls that it has
/// What is compared at a path constructor's case is the compiled case. Where that is a function of the clause's other arguments, `λ a. suc a`, it is no term for
/// What the note gives to paste, put into the text, brings it under the limit. The rule that is called most comes first, be it a bind, a constructor or another.
/// What the three tests below share: unary numbers, a path type that is a definition with a level and an implicit argument, `rfl`.
/// Where a term must be determined as it is read (an `elim`'s scrutinee type and motive
/// Where a λ or a clause binds more than the cube's dimensions, `λ k i. e` at a path between paths, the outer cube compares whole paths, and the refusal points at `e`, past
/// Where the case's own match carries index equations, the sentence in plain terms was there already. Its face and its two terms are listed as terms too.
/// Where the folded reading names a variable out of the blank's scope, the solution is read unfolded: as a graph, though it is a tree of 2ⁿ applications.
/// where the pruning IS forced, is still solved by it.
/// where the same spine with no metavariable around takes 0.4 s and 1.7 s); the nodes of a
/// which applies that notion itself; this test guards that such a pair stays linear there.
/// which enclosing definition is unfolded. An attempt that looks through `kdef` and finds `s r`
/// which needs all that it mentions.)
/// which two passes do not settle.
/// while the signature also reaches a solved implicit whose type names another (`g1`).
/// whose context is another than the comparison's (`k0`'s argument type waits at depth 0 for `?F`, which
/// whose heads differ and whose unfoldings are twin 2¹⁶-leaf trees with NO metavariable
/// Why the case is never rebuilt around what a face requires, to see whether that value would mend it. The value has the body's type on that
/// with it the waiting non-pattern constraint `?N zero ≟ zero` would become a pattern and CHOOSE
/// with the gate reading no head at all: every pair of two glued nodes goes to `glued`,
/// without comparing the two trees of 2¹⁶ leaves.
/// would have used).
/// would wake the obligation again: it asks the full zonk there and then and REPORTS the universe
/// Written implicits and levels still elaborate exactly as before (no metavariable is made), and
/// zonk builds and counts a few hundred nodes whose tree has 3·2³⁴. The scan for anything
/// Zonking walks each elimination spine to its head ONCE: a flat application `f z … z` of n
/// … and it says which two calls of one definition the comparison had gone on to compute, because it did not find their arguments
/// … and it shows their numbers in digits, so that two large sums that differ in one numeral are told apart at the first check. (The same
/// … and its read-only scans walk a zonk's OUTPUT once per node of its graph, not once per path:
/// … and of a pair with a blank in it, which blank was open: a lemma is no remedy for that. All that are open in the two calls are named:
/// … and the hint names only giveups of the comparison that was RUNNING: one whose comparison
/// … and where the two belong to a comparison that had been put off and was being run again, the place of its text:
/// … but nothing where no attempt on two calls of one definition fails: `num (pow2 20)` against `pow2 20`, two definitions. The
/// … leaving out pairs whose comparison comes back: the steps did not go there. The second argument of `Owes`
/// … nor two calls in whose trial another limit than the steps' ended the run: "did not finish in N steps" would be untrue of them.
/// … nor two calls that only conversion sees as calls of one definition. `T` and `T'` match on their argument, so `T (five + pow2 20)` and
/// … of a true equation too, if it is too costly to compute: the sentence says what antt did, and not that the text is wrong. Here its
];
a ∷ l = cons a l
abbrev add : ℕ → ℕ → ℕ
abbrev add : ℕ → ℕ → ℕ
abbrev after : ℕ → ℕ → ℕ
abbrev allTrue : (n : ℕ) → Bool
abbrev ap_plain : {B : Type 0} → List B → List B
abbrev app : (P zero → ℕ) → ℕ
abbrev app : {{F : ℕ → Type 0}} → ((n : ℕ) → F n) → F zero
abbrev app' : (F : ℕ → Type 0) → ((n : ℕ) → F (suc n)) → F (suc zero)
abbrev app2 : {{A B : Type 0}} → (A → B) → A → B
abbrev app2 : {{F : ℕ → Type 0}} → F zero → ((n : ℕ) → F n) → ℕ
abbrev app4 : (F : ℕ → Type 0) → ((n : ℕ) → F (suc n)) → ((n : ℕ) → F n) → ℕ
abbrev Ar {ℓ} : Type (ℓ + 1) → Type 2 → Type ((ℓ + 1) ⊔ 2)
abbrev arg : (z : T) → P (node z z)
abbrev at0 : ((i : 𝕀) → ℕ) → ℕ
abbrev atField : Fun → ℕ → ℕ
abbrev atFirst : Tagged
abbrev atFirst : ℕ → ℕ
abbrev atLate : Tagged
abbrev atLate : ℕ → ℕ
abbrev atLateField : Fun → ℕ → ℕ
abbrev atLateOp : Tagged
abbrev atMentioned : ℕ
abbrev atOp : Tagged
abbrev atOp : ℕ → ℕ
abbrev atOpPrefix : ℕ → ℕ
abbrev atPart : ℕ
abbrev atPlain : ℕ → ℕ
abbrev bad : Bool
abbrev bad : ℕ
abbrev badField : Fun → ℕ
abbrev badLate : Tagged
abbrev badLate : ℕ
abbrev big : ℕ
abbrev Big : ℕ → Type 0
abbrev blank : ℕ
abbrev by-clause : (n : ℕ) → Path (Path ℕ n n) (back n (rfl n)) (rfl n)
abbrev by-function : (n : ℕ) → Path (ℕ → ℕ) (λ m. suc m) (λ m. m)
abbrev by-lambda : (n : ℕ) → Path (Path ℕ n n) (back n (rfl n)) (rfl n)
abbrev by-pattern : Path (ℕ × ℕ → ℕ) (λ p. suc p.0) (λ p. p.0)
abbrev C : ℕ → Type 0
abbrev c : ℕ → ℕ
abbrev c11 : ℕ
abbrev c12 : ℕ
abbrev c7 : ℕ
abbrev cn : {{A : Type 0}} → A → List A → List A
abbrev const : {A B : Type 0} → A → B → A
abbrev D : (ℕ → Type 0) → Type 0
abbrev D : (ℕ → ℕ) → Type 0
abbrev D : ℕ → Type 0
abbrev D : ℕ → Type 0
abbrev dbl : ℕ → ℕ
abbrev dbl : ℕ → ℕ
abbrev direct : ℕ
abbrev double : ℕ → ℕ
abbrev dup {{ℓ}} : (A : Type ℓ) → A → R2 A
abbrev dup {ℓ} : {A : Type ℓ} → A → Pair A A
abbrev e5 : (c a2 b2 : ℕ) (p2 : Path ℕ a2 b2) (s : Path ℕ c c) (r : 𝕀) → Wrap (H r (s r))
abbrev e5b : (c a2 b2 : ℕ) (p2 : Path ℕ a2 b2) (s : Path ℕ c c) (r : 𝕀) → Wrap (s r)
abbrev ends : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → Bool
abbrev f : I2 → ℕ
abbrev f : T (suc zero) → Bool → Bool
abbrev f : ℕ → ℕ
abbrev F {{k}} : W {{k}} → ℕ → Type 0
abbrev F {{ℓ}} : Type ℓ → Type ℓ
abbrev fA : (i : 𝕀) → [ i = 0 ] → ℕ
abbrev fA : A → ℕ
abbrev Fam : ℕ → Type 0
abbrev Family : Type 0 → Type 1
abbrev first : {B : Type 0} → List B
abbrev five : ℕ
abbrev G {{k}} : W {{k}} → Type 0
abbrev g {{ℓ}} : (A : Type ℓ) → (a : A) → Sing {lv}({gt}) ({g})
abbrev g {{ℓ}} : (A : Type ℓ) → A → G {lv}A
abbrev G {{ℓ}} : Type ℓ → Type ℓ
abbrev g1 : ℕ → ℕ
abbrev gC : {n : ℕ} → T n → Px n → ℕ
abbrev good : ℕ
abbrev gQ : {{n : ℕ}} → (p : T n) → Px n → Q n p → ℕ
abbrev h : ℕ
abbrev H : 𝕀 → ℕ → ℕ
abbrev h4 : ℕ
abbrev holed : (A : 𝕀 → Type 0) (a : (k : 𝕀) → A k) (i : 𝕀) → A i
abbrev id {ℓ} : {A : Type ℓ} → A → A
abbrev id {ℓ} : {A : Type ℓ} → A → A
abbrev Id {ℓ} : {A : Type ℓ} → A → A → Type ℓ
abbrev id0 : {A : Type 0} → A → A
abbrev idn : ℕ → ℕ
abbrev idT : {{A : Type 1}} → A → A
abbrev ignPn : (n : ℕ) → P n → ℕ
abbrev ignY : {{A : Type 0}} → A → ((i : 𝕀) → [ i = 0 ] → Bool) → ℕ → ℕ
abbrev inc : ℕ → ℕ
abbrev k : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → List _ → ℕ
abbrev k : (p : (j : 𝕀) → Type 0 [ j = 0 ↦ ℕ | j = 1 ↦ (ℕ → ℕ) ]) → (x : Di false) → T p x
abbrev k : (p : (j : 𝕀) → Type 0 [ j = 0 ↦ ℕ | j = 1 ↦ (ℕ → ℕ) ]) → (x : Susp) → T p x
abbrev k : (p : (j : 𝕀) → Type 0 [ j = 0 ↦ ℕ | j = 1 ↦ ℕ ]) → (x : Di false) → T p x
abbrev k : W zero → ℕ
abbrev K : {{f : T → T}} → ((z : T) → P (f z)) → P ({}leaf{}) → T
abbrev k : {{F : ℕ → ℕ}} → Path ℕ (F zero) zero → ((n : ℕ) → Path ℕ (F n) (F n)) → ℕ
abbrev k : {{M : Type {universe}}} → (M → Unit) → M → M
abbrev k : ℕ → Di false → Type 2
abbrev k : ℕ → Di false → ℕ
abbrev k : ℕ → Susp → ℕ
abbrev K : ℕ → Type 0
abbrev K : ℕ → Type 0
abbrev k2 : {{F : ℕ → ℕ}} → ((n : ℕ) → Path ℕ (F n) (F n)) → Path ℕ (F zero) zero → ℕ
abbrev kdef : (g : ℕ → ℕ) (z : ℕ) → Path ℕ (g z) (g z) → Path ℕ (g z) (g z)
abbrev kdef : (g : ℕ → ℕ) (z : ℕ) → Path ℕ (g z) (g z) → Path ℕ (g z) (g z)
abbrev kHole : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → List ? → ℕ
abbrev kLevel : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → U → ℕ
abbrev l : ℕ → ℕ
abbrev Last : ℕ → Type 0
abbrev late : (n : ℕ) {B : Type 0} → List B
abbrev later : {{A R : Type 0}} → (A → R) → A → R
abbrev left : (r : R) → Five r r r r r
abbrev len : List ℕ → ℕ
abbrev len : List ℕ → ℕ
abbrev len : {A : Type 0} → List A → ℕ
abbrev level : ℕ
abbrev line : (i : 𝕀) → Bool
abbrev m5 : S¹ → ℕ
abbrev make-five : {x : R} → Five x x x x x
abbrev make-one : {x : R} → One x
abbrev map : {A B : Type 0} → (A → B) → List A → List B
abbrev mk : (p : (A : Type 0) × ℕ) → D (λ y. p.0)
abbrev mk : (p : (a : ℕ) × ℕ) → D (λ y. p.0)
abbrev mk : ℕ → {{b : ℕ}} → D b
abbrev mkW : (n : ℕ) → Wrap n
abbrev mkW : (n : ℕ) → Wrap n
abbrev mutual
abbrev mutual
abbrev mutual
abbrev mutual
abbrev mutual
abbrev mutual
abbrev mutual
abbrev mutual
abbrev nl : {{A : Type 0}} → List A
abbrev off : (n : ℕ) → Path ℕ n (suc n)
abbrev okField : Fun → ℕ
abbrev okFirst : Tagged
abbrev okFirst : ℕ
abbrev okLate : Tagged
abbrev okLate : ℕ
abbrev okLateField : Fun → ℕ
abbrev okLateOp : Tagged
abbrev okMentioned : ℕ
abbrev okOp : Tagged
abbrev okOp : ℕ
abbrev okPart : ℕ
abbrev once : (r : R) → One r
abbrev openField : Fun → ℕ
abbrev openFirst : Tagged
abbrev openLate : Tagged
abbrev openLate : ℕ
abbrev openLateField : Fun → ℕ
abbrev outer : {{P : Unit → Type 0}} {{a : P tt}} {{y : Unit}} → (Z : P tt → Unit → Type 0) → (m : Z a y) → Sing (Z a y) m → ((u : Unit) → P u) → Unit
abbrev overline : (A : 𝕀 → Type 0) (a : (k : 𝕀) → A k) (i : 𝕀) → A i
abbrev owedField : Fun → ℕ
abbrev owedFirst : ℕ
abbrev owedLate : ℕ
abbrev owedLateField : Fun → ℕ
abbrev owedOp : ℕ
abbrev owedOpPrefix : ℕ
abbrev owedPart : PackL
abbrev owedPlain : ℕ
abbrev P : ((i : 𝕀) → [ i = 0 ] → Bool) → Type 0
abbrev p : D false → ℕ
abbrev p : D false → ℕ
abbrev p1 : List ℕ
abbrev p1 : ℕ
abbrev p2 : List ℕ
abbrev p3 : ℕ
abbrev pair {{ℓ}} : {{A : Type ℓ}} → A → A → A
abbrev Pair {ℓ} : Type ℓ → Type ℓ → Type (ℓ + 1)
abbrev parity : S¹ → ℕ
abbrev Path : (A : Type 0) → A → A → Type 0
abbrev Path : (A : Type 0) → A → A → Type 0
abbrev Path : (A : Type 0) → A → A → Type 0
abbrev Path : (A : Type 0) → A → A → Type 0
abbrev Path : (A : Type 0) → A → A → Type 0
abbrev pc : (p : (φ : 𝔽) → [ φ ] → Bool) (ψ : 𝔽) → Bool
abbrev pick : {A : Type 0} {x : A} → Box x → ℕ → ℕ
abbrev pick2 : {A : Type 0} → {u : Wrap A} → A → A
abbrev pickU : {u : Unit {0}} → Bool → Bool
abbrev plus : ℕ → ℕ → ℕ
abbrev pow : ℕ → ℕ
abbrev pow2 : ℕ → ℕ
abbrev probe : (i : 𝕀) (P : ([ i = 0 ∨ i = 1 ] → Bool) → Type 0) (p : (g : [ i = 0 ∨ i = 1 ] → Bool) → P g → Bool) → [ i = 0 ] → Bool
abbrev pth : (p : (k : 𝕀) → [ k = 0 ] → Bool) (i : 𝕀) → Bool
abbrev pub app : {{A : Type 0}} → (A → ℕ) → A → ℕ
abbrev pub app' : {{A : Type 0}} → A → (A → ℕ) → ℕ
abbrev pub big : ℕ → ℕ → T
abbrev pub big : ℕ → ℕ → T
abbrev pub big2 : ℕ → ℕ → T
abbrev pub c : ℕ → ℕ → ℕ
abbrev pub ck : ℕ
abbrev pub ck' : ℕ
abbrev pub d : ℕ
abbrev pub dbl : ℕ → ℕ
abbrev pub dc : ℕ → ℕ
abbrev pub dck : ℕ → ℕ
abbrev pub dk : ℕ
abbrev pub dl : ℕ → ℕ
abbrev pub dlk : ℕ → ℕ
abbrev pub dp : ℕ
abbrev pub dpk : ℕ
abbrev pub dup : {{A : Type 0}} → A → Pair A A
abbrev pub dv : ℕ
abbrev pub F {{ℓ}} : ℕ → ℕ
abbrev pub grow {{ℓ}} : ℕ → Tr {{ℓ}}
abbrev pub Gℓ {{ℓ}} : ((i : 𝕀) → [ i = 0 ] → Bool) → Type (ℓ ⊔ 1) → Type ℓ
abbrev pub hℓ {{ℓ}} : (X : Type (ℓ ⊔ 1)) → (Gℓ {{ℓ}} (λ i. [ i = 0 ↦ true ]) X → ℕ) → Type ℓ → ℕ
abbrev pub K : ℕ → Type 0
abbrev pub k0 : K2 (suc zero)
abbrev pub K2 : ℕ → Type 0
abbrev pub leaves {{ℓ}} : Tr {{ℓ}} → ℕ → ℕ
abbrev pub lk : ℕ
abbrev pub mk : {{n : ℕ}} → D1 (suc n) → En n
abbrev pub mk : {{n : ℕ}} → Small (suc n) → K zero → En n
abbrev pub mk {{ℓ}} : (n : ℕ) → E (F {{ℓ}} n)
abbrev pub mk3 {{ℓ}} : {{A : Type 0}} (n : ℕ) → E3 (F {{ℓ}} n) A
abbrev pub ok : ℕ → ℕ
abbrev pub onto : ℕ → ℕ → ℕ
abbrev pub QV : ((i : 𝕀) → [ i = 0 ] → Bool) → Vec ℕ (suc (suc zero)) → Type 0
abbrev pub R : ((i : 𝕀) → [ i = 0 ] → Bool) → ℕ → Type 0
abbrev pub s0 : Small (suc zero)
abbrev pub sixteen : ℕ
abbrev pub sixteen : ℕ
abbrev pub sixteen : ℕ
abbrev pub Small : ℕ → Type 0
abbrev pub t : ℕ → ℕ
abbrev pub twice : ℕ → ℕ
abbrev pub twice : ℕ → ℕ
abbrev pub u : P (λ i. [ i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. vin j a (honest (e.0 a) b)) true ]) → ℕ
abbrev pub use3 : E3 (F {{0}} sixteen) ℕ
abbrev pub use4 : E3 (F {{0}} sixteen) ℕ
abbrev pub use4 : {{n : ℕ}} → (Vec ℕ (dbl n) → ℕ → ℕ) → Vec ℕ n → ℕ
abbrev pub useP : {{n : ℕ}} → (((j : 𝕀) → R (λ i. [ i = 0 ↦ true ]) n) → ℕ) → Vec ℕ n → ℕ
abbrev pub vk : ℕ
abbrev pub vw : ℕ
abbrev pub w : ℕ → ℕ
abbrev pub w0 : D1 (suc zero)
abbrev pub «use» : E (F {{0}} sixteen)
abbrev pub «use» : En zero
abbrev pub «use» : En zero
abbrev pub «use» : {{n : ℕ}} → (R (λ i. [ i = 0 ↦ true ]) n → ℕ) → Vec ℕ n → ℕ
abbrev R2 {{ℓ}} : Type ℓ → Type ℓ
abbrev refined : ℕ
abbrev refinedLevel : ℕ → ℕ
abbrev rfl : (n : ℕ) → Path ℕ n n
abbrev rfl {ℓ} : {A : Type ℓ} {a : A} → Id a a
abbrev s2 : ℕ → ℕ
abbrev s4 : ℕ → ℕ
abbrev s5 : (Q : ((i : 𝕀) → [ i = 0 ] → Bool) → Type 0) → ℕ → ℕ
abbrev s6 : ℕ → ℕ
abbrev second : (n : ℕ) → T n → ℕ
abbrev second : (n : ℕ) → T n → ℕ
abbrev Second : ℕ → Type 0
abbrev second : ℕ → ℕ → ℕ
abbrev sg : {{A : Type 0}} → (x : A) → Sing A x
abbrev size {ℓ} : LU {ℓ} → ℕ
abbrev Slot : (s t : ℕ → ℕ) → ℕ → Type 0
abbrev square : (n : ℕ) → (i j : 𝕀) → ℕ [ j = 1 ↦ zero ]
abbrev stated : ℕ → ℕ
abbrev t : D (λ y. C y)
abbrev t : D (λ y. c y)
abbrev t : D big
abbrev t : Tagged
abbrev T : Type 0
abbrev t : Type {sort}
abbrev T : ℕ → Type 0
abbrev t {{ℓ}} : (A : Type ℓ) → (a : A) → Sing {{ℓ}} ({gt}) ({g})
abbrev t {{ℓ}} : (A : Type ℓ) → A → G {{ℓ}} A
abbrev t5 : P (λ i. [ i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. vin j a (honest (e.0 a) b)) true ]) → ℕ → ℕ
abbrev tail : {{A : Type 0}} → List A → List A
abbrev tail : {{A : Type 0}} → List A → List A
abbrev ten : ℕ
abbrev test : (Zv : Bool → Unit → Type 0) (rv : Zv true tt) (dv : Unit → Bool) → Unit
abbrev test : Bool → T
abbrev the : (A : Type 0) → A → A
abbrev toy : (A : Type 0) (f : A → A → A) (e : (x : A) → x ≡ x) (a : A) → A
abbrev Twelve : Type 0
abbrev two_to : ℕ → ℕ
abbrev U : Type 0
abbrev U : Type 0
abbrev U {{ℓ}} : Type (ℓ + 1)
abbrev U {{ℓ}} : Type (ℓ + 1)
abbrev use0 : (𝕀 → Bool) → Bool
abbrev useP : {{X : Type 0}} → PackI X → ℕ
abbrev useQ : {{X : Type 0}} → TagQ X → ℕ
abbrev val : ℕ → ℕ
abbrev w : D false → N → ℕ
abbrev waited : ℕ
abbrev wide {ℓ} : LW {ℓ} → ℕ
abbrev written : (r : R) → Five r r r r r
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌∙◌ {ℓ} : {A : Type ℓ} {a b c : A} → a ≡ b → b ≡ c → a ≡ c
abbrev ◌∷◌ : {A : Type 0} → A → List A → List A
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
abbrev ◌⊕◌ : {A : Type 0} → List A → List A → List A
add (suc m) n = suc (add m n)
add (suc n) m = suc (add n m)
add zero m = m
add zero n = n
after (suc n) m = after n m
after zero m = m
all : {I M : Type 0} → (I → P M) → M → ℕ\nall h m = zero\n\
allTrue n = true
ap : {A B : Type 0} (f : A → B) {x y : A} → Path A x y → Path B (f x) (f y)
ap f e = λ i. f (e i)
ap_plain xs = xs
app f = f mkP
app f = f zero
app f a = f a
app' a f = f a
app' F f = f zero
app2 f a = f a
app2 t f = zero
app4 F f g = zero
Ar A B = A → B
arg z = mk
at : (F : ℕ → Type 0) (x : ℕ) → F x → ℕ
at F x u = x
at0 l = l 0
at_a_family : (F : Family ℕ) (x : ℕ) → F x → ℕ
at_a_family F x u = x
atField F (suc k) = zero
atField F zero = elim (F.map nil) as (λ _. ℕ) [ nil ↦ zero | cons _ _ ↦ zero ]
atFirst (suc k) = zero
atFirst = tagF _ (zero , zero)
atFirst zero = elim first as (λ _. ℕ) [ nil ↦ zero | cons _ _ ↦ zero ]
atLate (suc k) = zero
atLate = tagL zero _ (zero , zero)
atLate zero = elim (late zero) as (λ _. ℕ) [ nil ↦ zero | cons _ _ ↦ zero ]
atLateField F (suc k) = zero
atLateField F zero = elim (F.pick zero) as (λ _. ℕ) [ nil ↦ zero | cons _ _ ↦ zero ]
atLateOp = zero ⊲ (_ , (zero , zero))
atMentioned = let t = tagQ zero _ in (unfold shut in shut (useQ t))
atOp (suc k) = zero
atOp = _ ▹ (zero , zero)
atOp zero = elim (nil ⊕ nil) as (λ _. ℕ) [ nil ↦ zero | cons _ _ ↦ zero ]
atOpPrefix (suc k) = zero
atOpPrefix zero = elim (◌⊕◌ nil nil) as (λ _. ℕ) [ nil ↦ zero | cons _ _ ↦ zero ]
atPart = let p = packI zero nil in (unfold shut in shut (useP p))
atPlain (suc k) = zero
atPlain zero = elim (ap_plain nil) as (λ _. ℕ) [ nil ↦ zero | cons _ _ ↦ zero ]
back : (n : ℕ) → Path ℕ n n → Path ℕ n n
back n p = p
bad = app true
bad = app2 zero allTrue
badField F = elim (Fun.map {X = List ℕ} F nil) [ nil ↦ zero | cons _ _ ↦ zero ]
badLate = elim (late {B = ℕ} zero) [ nil ↦ zero | cons _ _ ↦ zero ]
badLate = tagL {{n = zero}} zero isZero (zero , zero)
beneath : (Y : Type 0) (F : ℕ → Type 0) (x : ℕ) → (Y → F x) → ℕ
beneath Y F x u = x
Big (suc n) = Big n × Big n
big (suc n) k = node (big n (twice k)) (big n (suc (twice k)))
big (suc n) k = node (big n (twice k)) (big n (suc (twice k)))
big = dbl (dbl (dbl (dbl (dbl (dbl (suc (suc (suc (suc (suc zero))))))))))
Big zero = ℕ
big zero k = leaf k
big zero k = leaf k
big2 (suc n) k = node (big2 n (onto k k)) (big2 n (suc (onto k k)))
big2 zero k = leaf k
blank = let xs : List _ = nil in (unfold shut in const shut xs)
both : (Y : Type 0) (F : ℕ → Y → Type 0) (x : ℕ) (y : Y) → F x y → ℕ
both Y F x y u = x
by-clause n k i = n
by-function n = λ k m. m
by-lambda n = λ k i. n
by-pattern = λ k (a , b). a
by_a : (i : Two) → Is i.a → ℕ
by_a i p = zero
c (suc n) = λ x. x
c = zero
C y = Sing y
c y = suc y
c zero = λ (x : P (λ i. [ i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. vin j a (honest (e.0 a) b)) true ])). x
c11 = app (vcons zero)
c12 = app on
c7 = app suc
ck = app (λ (x : Pair _ _). zero) ({DUPS})
ck' = app' ({DUPS}) (λ (x : Pair _ _). zero)
cn x xs = cons x xs
const a b = a
const BESIDE_A_REPEATED_VARIABLE: &str = "
const NUMBERS_AND_PATHS: &str = "
const PAIR_TEST: &str = "\
const PRE: &str = "\
const UNDER_A_BINDER: &str = "\
const WHERE_PRE: &str = "\
d = «use» (λ (x : R (λ i. [ i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. vin j a (honest (e.0 a) b)) true ]) _). zero) (vcons zero vnil)
D a = ℕ
D b = Sing b
D g = (y : ℕ) → g y → ℕ
D g = (y : ℕ) → Sing (g y)
data A : Type 0 where
data Big : Type 2 where
data Bit : Type 0 where
data Bit2 : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Box {A : Type 0} : A → Type 0 where
data D : Bool → Type 0 where
data D : Type 0 where
data Di : Bool → Type 0 where
data Di : Bool → Type 0 where
data Fin : ℕ → Type 0 where
data Five (x y z u v : R) : Type 0 where
data Holds (s t : ℕ → ℕ) (m : (l : ℕ) → Slot s t l) (x : ℕ) : Type 0 where
data I2 : Type 0 where
data Is : ℕ → Type 0 where
data IsZero : ℕ → Type 0 where
data IsZero : ℕ → Type 0 where
data List (A : Type 0) : Type 0 where
data List (A : Type 0) : Type 0 where
data LU {ℓ} : Type ℓ where
data LW {ℓ} : Type 0 where
data N : Type 0 where
data Of (o : One) : Type 0 where
data One (x : R) : Type 0 where
data P (a b : ℕ) : Type 0 where
data P (M : Type 0) : Type 0 where\n  p : P M\n\
data P (n : ℕ) : Type 0 where
data P (t : T) : Type 0 where
data P : ℕ → Type 0 where
data P : ℕ → Type 0 where
data PackI : Type 0 → Type 1 where
data PackL : Type 1 where
data PT : Type 0 → Type 1 where
data PT : Type 0 → Type 1 where
data Px : ℕ → Type 0 where
data Q (a : ℕ) : Type 0 where
data Q : (n : ℕ) → T n → Type 0 where
data R : ℕ → Type 0 where
data R : ℕ → Type 0 where
data Sing (A : Type 0) (x : A) : Type 0 where
data Sing (n : ℕ) : Type 0 where
data Sing (n : ℕ) : Type 0 where
data Sing (n : ℕ) : Type 0 where
data Sing {{ℓ}} (X : Type ℓ) (x : X) : Type ℓ where
data Susp : Type 0 where
data Susp : Type 0 where
data Susp : Type 0 where
data S¹ : Type 0 where
data T (n : ℕ) : Type 0 where
data T : Type 0 where
data Tagged : Type 0 where
data Tagged : Type 0 where
data TagQ : Type 0 → Type 1 where
data U : Type 0 where
data Unit : Type 0 where
data Unit : Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data W {{k}} : Type k where
data Wrap (n : ℕ) : Type 0 where
data Wrap (n : ℕ) : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
dbl (suc n) = suc (suc (dbl n))
dbl (suc n) = suc (suc (dbl n))
dbl n = add n n
dbl zero = zero
dbl zero = zero
dc m = «use» (λ (x : R (λ i. [ i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. vin j a (honest (e.0 a) b)) true ]) _). m) (vcons m vnil)
dck m = «use» (λ (x : R (λ i. [ i = 0 ↦ true ]) _). m) (vcons m vnil)
direct = k2 (λ n i. suc n) (λ i. zero)
dk = «use» (λ (x : R (λ i. [ i = 0 ↦ true ]) _). zero) (vcons zero vnil)
dl m = let k : ℕ = suc m in «use» (λ (x : R (λ i. [ i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. vin j a (honest (e.0 a) b)) true ]) _). k) (vcons k vnil)
dlk m = let k : ℕ = suc m in «use» (λ (x : R (λ i. [ i = 0 ↦ true ]) _). k) (vcons k vnil)
double (suc n) = suc (suc (double n))
double zero = zero
dp = useP (λ (x : (j : 𝕀) → R (λ i. [ i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. vin j a (honest (e.0 a) b)) true ]) _). zero) (vcons zero vnil)
dpk = useP (λ (x : (j : 𝕀) → R (λ i. [ i = 0 ↦ true ]) _). zero) (vcons zero vnil)
dup a = pair a a
dup a = λ P p. p a a
dup A a = (a , a)
dv = use4 (λ v (y : QV (λ i. [ i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. vin j a (honest (e.0 a) b)) true ]) v). y) (vcons zero vnil)
e5 c = let g : ℕ → ℕ = _ in λ a2 b2 p2 s r. mkW (H r (kdef g (p2 r) s r))
e5b c = let g : ℕ → ℕ = _ in λ a2 b2 p2 s r. mkW (kdef g (p2 r) s r)
ends i = [ i = 0 ↦ id {{0}} true | i = 1 ↦ false ]
f (p w i) false = true
f (p w i) true = false
f (pt n) = ?a
f (seg n i) = suc n
f (suc n) = n
f : {A : Type 0} → C A → Unit {0}\nf x = tt\ng : Unit {0} → ℕ\ng u = zero\n";
F A = A
f c false = true
f c true = true
F n = leaves {{ℓ}} (grow {{ℓ}} n) zero
F y _ = G {{k}} y
f zero = id zero
fA a = gC (zero , zero) (px (suc zero))
fA i = gQ (zero , zero) (px (suc zero)) (q (suc zero) (zero , zero))
Fam (suc n) = ℕ
Fam zero = ℕ × ℕ
Family A = A → Type 0
field : (j : Two) → Is j.a → ℕ
field j p = by_a _ p
first = nil
five = suc (suc (suc (suc (suc zero))))
fn a_binders_type_is_walked_once_for_all_the_blanks_beneath_it() {
fn a_binders_type_that_is_left_to_later_binders_costs_little() {
fn a_blank_for_a_function_is_read_as_its_eta_expansion() {
fn a_blank_handed_down_between_two_numbers() -> String {
fn a_blank_stands_in_a_binders_type_and_in_a_later_blanks() {
fn a_blank_that_a_let_before_it_holds_has_one_number() {
fn a_blank_that_is_handed_down_between_two_numbers_costs_little() {
fn a_blank_under_ap_is_solved_beside_the_path() {
fn a_boundary_refusal_at_a_lambda_points_at_its_body() {
fn a_boundary_refusal_at_a_path_constructors_case_points_at_the_clauses_body() {
fn a_boundary_refusal_past_further_binders_quotes_the_sides_at_them() {
fn a_call_on_a_variable_that_a_solved_blank_took_is_shared() {
fn a_case_that_is_a_function_of_other_arguments_is_quoted_at_them() {
fn a_chain_of_doubling_solutions_is_written_as_a_graph() {
fn a_chain_of_solutions_in_a_clause_is_shared_too() {
fn a_check_that_waits_in_a_case_of_a_mutual_function_is_closed_over_its_own_telescope() {
fn a_clause_body_with_a_metavariable_is_solved_and_admitted() {
fn a_constructor_under_eta_expansion_against_an_unknown_type_says_its_type() {
fn a_dear_look_for_the_repeated_variable_is_the_last_thing_tried() {
fn a_flat_spine_under_an_inserted_implicit_zonks_in_linear_time() {
fn a_function_found_under_an_eliminator_gets_no_lambda() {
fn a_goal_lists_a_path_constructors_case_that_waits_for_it_once() {
fn a_kept_question_is_closed_over_a_lets_type_and_a_tuples_whole_as_elaborated() {
fn a_kept_question_is_closed_over_lets_as_elaborated() {
fn a_kept_question_under_a_let_whose_type_names_the_lets_above_reaches_the_kernel() {
fn a_large_solution_with_no_let_in_scope_is_not_remarked_on() {
fn a_let_with_no_expected_type_does_not_read_its_bodys_type_back() {
fn a_level_that_is_open_elsewhere_unfolds_nothing() {
fn a_limit_on_memory_shows_no_calls() {
fn a_literals_chained_lengths_are_admitted_once_each() {
fn a_long_mismatch_beside_an_open_blank_is_worded() {
fn a_long_wait_has_a_row_and_a_note() {
fn a_metavariable_met_after_a_failed_attempt_is_solved_by_the_folded_value() {
fn a_metavariable_split_then_refused_beneath_a_failed_attempt_is_reported() {
fn a_metavariable_split_then_refused_beneath_a_failed_attempt_is_reported_on_the_type_path_too() {
fn a_metavariable_under_a_face_is_solved_under_it() {
fn a_metavariable_under_a_let_is_solved() {
fn a_mismatch_beneath_blanks_is_told_without_doubling() {
fn a_mutual_blocks_clause_with_a_course_of_values_call_and_a_where_block_is_admitted() {
fn a_mutual_blocks_where_bound_functions_reach_the_kernel() {
fn a_normal_form_is_read_until_it_decides() {
fn a_one_element_type_is_solved_whatever_order_the_metavariables_stand_in() {
fn a_pair_that_is_read_in_part_waits_for_what_the_whole_would() {
fn a_pass_outside_a_task_refuses_a_term_too_deep_for_its_stack() {
fn a_placeholder_at_a_cubical_sort_is_refused_cleanly_and_a_universe_valued_implicit_is_solved() {
fn a_placeholder_determined_only_through_the_full_fallback() {
fn a_placeholder_is_a_metavariable_in_checked_position_only() {
fn a_postponed_boundary_comparison_keeps_its_kind() {
fn a_postponed_comparison_that_turns_out_false_is_reported() {
fn a_pruning_does_not_turn_on_how_much_is_read() {
fn a_refusal_beside_many_open_types_is_worded() {
fn a_refusal_of_the_kernels_shows_a_solved_level_as_its_solution() {
fn a_scan_of_a_zonked_term_is_linear_in_its_graph() {
fn a_scope_violation_where_conversion_does_not_look_waits_and_is_resolved() {
fn a_solution_not_worth_sharing_is_written_out_in_a_function_by_clauses() {
fn a_solution_that_is_a_let_costs_what_its_name_costs() {
fn a_solution_that_is_a_let_is_cheap_in_a_mutual_block() {
fn a_solution_that_is_huge_as_a_tree_costs_its_graph() {
fn a_solution_that_is_read_unfolded_is_a_graph() {
fn a_solution_that_took_long_to_write_is_remarked_on() {
fn a_solved_metavariable_meets_its_own_solution_at_a_record_type_without_its_fields() {
fn a_step_limit_blames_nothing_that_was_solved_at_once_and_shows_the_types_as_solved() {
fn a_step_limit_leaves_out_two_calls_whose_comparison_comes_back() {
fn a_step_limit_met_while_unfolding_one_definition_at_two_levels_shows_the_open_level() {
fn a_step_limit_quotes_two_long_calls_or_names_their_definition() {
fn a_step_limit_says_of_two_calls_with_a_blank_that_the_blank_was_open() {
fn a_step_limit_shows_no_calls_that_nobody_wrote() {
fn a_step_limit_shows_no_calls_where_no_attempt_failed() {
fn a_step_limit_shows_no_calls_whose_trial_would_be_cut_short() {
fn a_step_limit_shows_the_first_two_calls_that_the_comparison_went_on_to_compute() {
fn a_step_limit_shows_the_two_calls_of_a_true_equation_too() {
fn a_step_limit_shows_the_types_as_solved_with_their_numbers_in_digits() {
fn a_step_limit_tells_the_place_of_two_calls_of_a_comparison_that_was_put_off() {
fn a_type_argument_solved_before_its_own_metavariables_still_determines_the_level() {
fn a_type_is_free_of_a_repeated_variable_up_to_conversion() {
fn a_type_that_shares_its_parts_is_free_of_a_repeated_variable() {
fn a_typed_binders_annotation_reaches_the_kernel_as_elaborated() {
fn a_universe_obligation_that_only_waits_again_does_not_scan_its_type() {
fn a_variable_whose_type_names_the_repeated_one_may_not_be_used() {
fn a_where_bound_functions_signature_reaches_the_kernel_as_elaborated() {
fn a_where_function_with_a_clause_left_open_is_not_held_to_its_clauses() {
fn an_implicit_beneath_a_chain_of_aliases_is_found_without_its_large_neighbor() {
fn an_omitted_implicit_field_is_reported() {
fn an_omitted_implicit_is_inferred_and_admitted() {
fn an_open_field_of_a_blank_is_told_what_to_write() {
fn an_over_applied_solution_is_written_with_no_redex() {
fn an_undetermined_term_is_a_user_error() {
fn an_unfit_obligation_with_nothing_to_wake_it_is_answered_at_its_site() {
fn asking_for_a_sorts_derived_entry_notes_the_sorts_row_whether_or_not_it_has_one() {
fn asking_the_kernel_about_an_undetermined_term_is_a_user_error() {
fn at_a_limit_a_chain_of_binds_is_remarked_on() {
fn at_a_limit_a_chain_of_lets_is_remarked_on() {
fn at_a_limit_nothing_is_pasted_for_a_rule_of_another_file() {
fn at_a_limit_the_composite_of_a_constructor_is_remarked_on() {
fn at_a_limit_the_composite_with_no_name_is_remarked_on() {
fn at_a_limit_the_name_for_a_composite_over_an_instance_is_pasted() {
fn at_a_limit_the_name_for_the_composite_is_pasted() {
fn beside_a_repeated_variable(texts: &[[&str; 3]], want: Status) {
fn chained_lets(n: usize, written: bool) -> String {
fn chained_solutions_are_written_once_each() {
fn checked_within(src: String, steps: u64) -> crate::session::Checked {
fn closing_a_type_that_mentions_a_face_local_system_does_not_leave_the_face() {
fn closing_over_a_binder_whose_type_binds_a_dimension() {
fn dear_types_behind_the_place_that_forces_are_not_asked() {
fn dups(n: usize) -> String {
fn first_error(c: &Checked, name: &str) -> (Status, Option<EK>, String) {
fn id_chains_elaborate_in_linear_steps_under_a_small_limit() {
fn inverting_goes_before_what_depends_is_dropped() {
fn metavariables_under_binders_are_solved_through_their_spines() {
fn nothing_is_pruned_where_conversion_does_not_look() {
fn nothing_is_said_in_plain_terms_that_only_says_the_required_term_again() {
fn nothing_is_said_in_plain_terms_with_a_blank_open_in_a_face_or_of_another_face() {
fn one_definition_at_a_solved_level_vector_and_at_its_solution_is_one_head() {
fn one_definition_at_a_solved_level_vector_is_one_head_at_a_record_type_too() {
fn one_value_is_compared_without_its_type() {
fn plans_of_one_tree_give_one_auxiliary_definition() {
fn stopped_comparing(text: &str, name: &str, steps: u64) -> (String, Option<[String; 2]>) {
fn the_edit_for_an_omitted_implicit_field_says_where_its_braces_go() {
fn the_edit_for_an_omitted_implicit_follows_how_its_head_is_applied() {
fn the_hint_names_only_giveups_of_the_comparison_that_was_running() {
fn the_level_of_a_type_argument_is_found_in_either_argument_order() {
fn the_refusal_for_an_undetermined_term_names_the_edit_for_each_origin() {
fn the_same_placeholder_without_the_shared_head_was_always_undetermined() {
fn the_sentence_in_plain_terms_leaves_the_refusals_computed_sides_alone() {
fn the_sentence_in_plain_terms_rebuilds_nothing() {
fn the_signature_is_settled_before_the_body() {
fn the_terms_of_the_plain_sentence_are_listed_where_the_match_has_index_equations() {
fn the_types_as_solved_are_read_back_in_the_comparisons_own_context() {
fn two_long_calls_get_the_room_that_the_whole_message_leaves() {
fn unit_arg_program(hole: &str, wrap: &str, k: &str) -> String {
fn what_inverts_at_sight_goes_before_what_is_dear() {
fn what_is_dear_does_not_go_before_the_question_that_forces() {
fn what_is_written_for_the_kernel_counts_as_memory() {
fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
fn written_arguments_make_no_metavariables_and_rigid_mismatches_still_fail() {
G _ = ℕ
G A = {g}
g A a = a
g A a = it
g1 n = n where
gC p q = zero
go _ _ _ _ = zero
go {{a b c}} : {{P : W {{c}} → Type 0}} → (R : ℕ → W {{a ⊔ b}} → Type 0) → ((z : ℕ) → ((y : W {{a ⊔ b}}) → R z y) → (y : W {{c}}) → P y) → W {{a}} → W {{b}} → ℕ
good = app2 true allTrue
gQ p r s = zero
grow (suc n) = nd (grow n) (grow n)
grow zero = lf
Gℓ f X = Wd {{ℓ}}
h = app2 (λ x. id x) zero
H r x = hcom 0 1 x [ r = 0 ↦ j. x | r = 1 ↦ j. x ]
h4 = app {{F = λ n. ?}} suc
holed A a i = ?
hℓ X g B = zero
id x = x
id x = x
Id {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
id0 x = x
idn x = x
idT x = x
ignPn n q = zero
ignY y p n = zero
inc n = suc n
infix 4 ◌≡◌
infix 4 ◌≡◌
infixl 6 ◌+◌
infixl 6 ◌+◌
infixl 6 ◌+◌
infixr 30 ◌∙◌
infixr 5 ◌∷◌
infixr 5 ◌⊕◌
instance abbrev i : C ℕ\ni = record { c = zero }\n\
k (cw n) = suc n
k (pw i) = suc zero
k : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → List _ → ℕ
K _ = ℕ
k a (dm c i) = suc zero
k a (dm c i) = ℕ → Big
k a (merid c i) = suc zero
k a dn = Ar _ Big
k a dn = zero
k a ds = second _ true
k a ds = ℕ → Big
k a north = zero
k a south = second _ true
k dw = zero
k f m = m
k i xs = zero
k i xs = zero
K n = ℕ
k p (dm c i) = coe 0 i (j. p j) (suc zero)
k p (dm c i) = coe 0 i (j. p j) (suc zero)
k p (merid b i) = coe 0 i (j. p j) (suc zero)
k p dn = zero
k p dn = zero
k p ds = zero
k p ds = λ n. n
k p north = zero
K p q = leaf
k p q = zero
k p south = λ n. n
K x = E (big sixteen zero)
k0 = inE
k2 q p = zero
K2 x = E (big2 sixteen zero)
kdef g z s = s
kdef g z s = s
kHole : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → List ? → ℕ
kHole i xs = zero
kHole i xs = zero
kLevel : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → U → ℕ
kLevel i x = zero
kLevel i x = zero
l x = let y : ℕ = suc x in const x y
Last (suc n) = Last n
Last zero = ℕ
late n = nil
later f a = f a
leaves (nd a b) k = leaves a (leaves b k)
leaves lf k = suc k
left r = make-five
len xs = elim (tail xs) [ nil ↦ zero | cons _ _ ↦ zero ]
len xs = elim (tail xs) [ nil ↦ zero | cons _ _ ↦ zero ]
len xs = zero
level = let T = U in (unfold shut in let h : T → ℕ = λ x. shut in zero)
line i = id {{0}} true
lk = hℓ (Type 0) (λ (x : Gℓ (λ j. [ j = 0 ↦ true ]) (Type 0)). zero) ℕ
m5 (loop i) = go (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (zero)))))))))))))))))))))
m5 base = zero
make-five = five
make-one = one
map f (cons a l) = f a ∷ map f l
map f nil = nil
mk a {{b = b}} = it
mk n = inE
mk p = λ y a. zero
mk p = λ y. it
mk s k = inEn
mk w = inEn
mk3 n = inE3
mkW n = mk
mkW n = mk
mod _ (g : Unit {0} → ℕ) (f : ℕ → Unit {0}) where
mod _ (g : Unit {{0}} → ℕ) (f : ℕ → Unit {{0}}) (g2 : ℕ → ℕ → ℕ) (gG : ((ℕ → ℕ) → ℕ) → ℕ)
mod _ (HT : U → Type 0) (K : (X : Type 0) → X → Type 0) where
mod _ (HT : U → Type 0) where
mod _ (M : Mag) where
mod _ (M : Mag) where
mod _ (M : Mag) where
mutual
mutual
mutual
mutual
mutual
mutual
n + suc m = suc (n + m)
n + zero = n
nl = nil
off = λ m j. suc m
ok : {{A : Type 0}} {{a : A}} → Same a a
ok = same
ok = λ (x : P (λ i. [ i = 0 ↦ true ])). x
okField F = elim (F.map {X = List ℕ} nil) [ nil ↦ zero | cons _ _ ↦ zero ]
okFirst = elim (first {B = ℕ}) [ nil ↦ zero | cons _ _ ↦ zero ]
okFirst = tagF {{n = zero}} isZero (zero , zero)
okLate = elim (late zero {B = ℕ}) [ nil ↦ zero | cons _ _ ↦ zero ]
okLate = tagL zero {{n = zero}} isZero (zero , zero)
okLateField F = elim (F.pick zero {Y = ℕ}) [ nil ↦ zero | cons _ _ ↦ zero ]
okLateOp = ◌⊲◌ zero {{n = zero}} (isZero , (zero , zero))
okMentioned = let t = tagQ zero {{n = zero}} isZero in elim zero [ zero ↦ useQ t | suc k ↦ zero ]
okOp = elim (◌⊕◌ {A = ℕ} nil nil) [ nil ↦ zero | cons _ _ ↦ zero ]
okOp = ◌▹◌ {{n = zero}} isZero (zero , zero)
okPart = let p = packI zero {{X = List ℕ}} nil in elim zero [ zero ↦ useP p | suc k ↦ zero ]
on_a_line : (F : ℕ → 𝕀 → Type 0) (x : ℕ) → ((i : 𝕀) → F x i) → ℕ
on_a_line F x u = x
on_a_loop : (F : (x : ℕ) → Path ℕ x x → Type 0) (x : ℕ) → ((e : Path ℕ x x) → F x e) → ℕ
on_a_loop F x u = x
once r = make-one
onto (suc n) m = suc (onto n m)
onto zero m = m
openField F = let f = F.map in zero
openFirst = tagF _ _
openLate = let xs = late zero in zero
openLate = tagL zero _ _
openLateField F = let xs = F.pick zero in zero
outer Z m s d = tt
overline A a i = id {{0}} (a i)
owedField F = elim (F.map nil) [ nil ↦ zero | cons _ _ ↦ zero ]
owedFirst = elim first [ nil ↦ zero | cons _ _ ↦ zero ]
owedLate = elim (late zero) [ nil ↦ zero | cons _ _ ↦ zero ]
owedLateField F = elim (F.pick zero) [ nil ↦ zero | cons _ _ ↦ zero ]
owedOp = elim (nil ⊕ nil) [ nil ↦ zero | cons _ _ ↦ zero ]
owedOpPrefix = elim (◌⊕◌ nil nil) [ nil ↦ zero | cons _ _ ↦ zero ]
owedPart = packL zero nil (elim zero [ zero ↦ nil | suc k ↦ nil ])
owedPlain = elim (ap_plain nil) [ nil ↦ zero | cons _ _ ↦ zero ]
p (df n) = suc n
p (df n) = suc n
p (dl n i) = n
p (dl n i) = n
P f = ℕ
p1 = app' _ suc
p1 = pair nl (cn zero nl)
p2 = pair (cn zero nl) nl
p3 = app4 _ suc (λ n. true)
Pair A B = (P : Type ℓ) → (A → B → P) → P
pair a b = a
parity = elim [ base ↦ zero | loop i ↦ suc zero ]
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
pc p ψ = id {{0}} true
pick b n = n
pick2 a = a
pickU b = b
plus (suc n) m = suc (plus n m)
plus zero m = m
pow (suc n) = dbl (pow n)
pow zero = suc zero
pow2 (suc n) = pow2 n + pow2 n
pow2 zero = suc zero
probe i P p = [ i = 0 ↦ p ([ i = 0 ↦ true ]) _ ]
pth p i = id {{0}} true
pub c : ℕ
pub data Bool : Type 0 where
pub data E (n : ℕ) : Type 0 where
pub data E (t : T) : Type 0 where
pub data E2 (t : T) (n : ℕ) : Type 0 where
pub data E3 (n : ℕ) (A : Type 0) : Type 0 where
pub data En (n : ℕ) : Type 0 where
pub data En (n : ℕ) : Type 0 where
pub data List (A : Type 0) : Type 0 where
pub data Pair (A B : Type 0) : Type 0 where
pub data T : Type 0 where
pub data T : Type 0 where
pub data Tr {{ℓ}} : Type ℓ where
pub data Vec (A : Type 0) : ℕ → Type 0 where
pub data Wd {{ℓ}} : Type ℓ where
pub data ℕ : Type 0 where
pub data ℕ : Type 0 where
pub(super) const INSIDE_A_HEADER: [&str; 3] = [
pub(super) fn under_a_header_that_leaves_something_out(inside: &str) -> String {
QV f v = ℕ
R f n = Vec ℕ n
R2 A = (x : A) × A
record C (A : Type 0) : Type 0 where\n  c : A\n\
record Fun : Type 1 where
record Loop (a : ℕ) : Type 0 where
record Mag : Type 1 where
record One : Type 0 where
record P : Type 0 where
record Q : Type 0 where
record R : Type 0 where
record Top {{ℓ}} (A : Type ℓ) : Type ℓ where
record Top {ℓ} (A : Type ℓ) : Type ℓ where
record Two : Type 0 where
record Two : Type 0 where
record Wrap (A : Type 0) : Type 0 where
refined = let xs = id0 nil in (unfold shut in shut (len xs))
refinedLevel (suc k) = zero
refinedLevel zero = let x = id lw in wide x
rfl n = λ _. n
rfl {a = a} = λ i. a
s0 = inEn
s2 n = ign (λ i. [ i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. vin j a (honest (e.0 a) b)) true ]) n where
s4 n = h n n where
s5 Q n = n where
s6 n = h n n where
Second _ = Twelve → ℕ
second a b = b
second n t = n
second n t = n
sg x = wrap
shut : ℕ
shut : ℕ → ℕ
shut : ℕ → ℕ
shut = zero
shut n = n
shut n = n
sixteen = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))
sixteen = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))
sixteen = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))
size x = zero
Slot s t l = Box s t (s l) (t (s l))
Small n = En n
square n = λ i j. n
stated (suc k) = zero
stated zero = let x = lu in size x
suc m + n = suc (m + n)
suc m + n = suc (m + n)
T (suc n) = Bool
T (suc n) = Bool
T (suc n) = ℕ × ℕ
t : (A : Type 0) (f : A → A → A) (e : (x : A → A) → x ≡ x) (k : (x : A → A) → x ≡ x → A) (a : A) → A
t : (f : T → ℕ → ℕ) (x : T) → Path ℕ (f x (id zero)) (f x zero)
t : (ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ
t : ℕ → ℕ → ℕ → ℕ → ℕ
T = Last (pow {n})
t = let B : Type 0 = _ in let part : (x : ℕ) × Second x → B = λ a. a.1 in B
t = mk _
t = mk _
t = mk zero
t = tag _
t = λ (x : P (λ i. [ i = 0 ↦ true | i = 0 ↦ ko (λ A B e j a b. vin j a (honest (e.0 a) b)) true ])). x
t A a = g {lv}A a
t A a = g {lv}A a
t a b c d = us (λ y. y _ (tag (y _ (tag zero)))) (tag a)
t A f e k a =
t f x = λ _. f x zero
t g a y = let F : ℕ → ℕ = λ x. {deep} in let e0 : Same (F a) (F a) = ok in
T p (dm c i) = p i
T p (dm c i) = p i
T p (merid b i) = p i
T p dn = ℕ
T p dn = ℕ
T p ds = ℕ
T p ds = ℕ → ℕ
T p north = ℕ
T p south = ℕ → ℕ
t w = go {{_, _, k}} (λ z y. F {{k}} y z) (λ z f. f) w w
T zero = ℕ
T zero = ℕ
T zero = ℕ
t {{k}} : W {{k}} → ℕ
t5 x m = m
tail xs = xs
tail xs = xs
ten = five + five
test b = K arg (elim b [ true ↦ mk | false ↦ mk ])
test Zv rv dv = outer Zv (k (λ x. tt) _) (sg rv) dv
the A a = a
toy A f e a = let y = (let x1 = f a a in let x2 = f x1 x1 in let x3 = f x2 x2 in let x4 = f x3 x3 in let x5 = f x4 x4 in let x6 = f x5 x5 in let x7 = f x6 x6 in let x8 = f x7 x7 in let x9 = f x8 x8 in let x10 = f x9 x9 in let x11 = f x10 x10 in let x12 = f x11 x11 in e x12) in a
Twelve = Big {twelve}
twice (suc n) = suc (suc (twice n))
twice (suc n) = suc (suc (twice n))
twice zero = zero
twice zero = zero
two_to (suc n) = double (two_to n)
two_to zero = 1
U = Type ℓ
U = Type ℓ
U = Unit {0}
U = Unit {{0}}
u x = x
us : {{n : ℕ}} → (((t : K n) → Tag t → ℕ) → ℕ) → Tag n → ℕ
us f g = zero
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};
use super::growth::grows_less_than;
use super::KERNEL_ONLY_PRE;
use0 l = l _
use3 = mk3 {lvl}sixteen
use4 = mk3 {lvl}{{A = _}} sixteen
use4 f v = zero
useP f v = zero
useP p = zero
useQ t = zero
val k =
vk = use4 (λ v (y : QV (λ i. [ i = 0 ↦ true ]) v). y) (vcons zero vnil)
vw = use4 (λ v (y : QV (λ i. [ i = 0 ↦ true ]) v). y) (vcons zero (vcons zero vnil))
w dm (np x i) = w dm x
w dm (ns x) = w dm x
w dm nz = zero
w dn (np x i) = w dn x
w dn (ns x) = suc (w dn x)
w dn nz = zero
w n = h n where
w0 = inE2
waited = k (λ i. zero) (λ n i. suc n)
whole : ℕ
whole = const zero (id {{0}} {{A = ℕ}} _)
wide x = zero
written r = make-five {x = r}
xs ⊕ ys = ys
zero + n = n
zero + n = n
{body}  t (es o) A f e k a = u o A f e k a
{chain}
{chain}  let q : P w20 = mkP in
{leaf_clause}
{}{}{}",
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
«use» = mk {arg}s0 k0
«use» = mk {arg}w0
«use» = mk {lvl}sixteen
«use» f v = f v
◌∙◌ {a = a} p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ _. a | i = 1 ↦ j. q j ]
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
