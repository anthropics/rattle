
















                                (λ a₃ b₃ c₁ w₁ H₈. suc (H₈.1.0 j refl)) k q₄ a₂ b₂ c w H₇ ]) refl H₆)
                            [ nil ↦ λ q₄ H₇. J ℕ zero (λ k₁ q₄'. (a₃ : A) (b₃ : A) (H₈ : Bl (suc (suc k₁)) (cons (suc k₁) a₃ (cons k₁ b₃ (J ℕ zero (λ k' _. Vec A k') nil k₁ q₄')))) → ℕ) (λ a₃ b₃ H₈. zero) k q₄ a₂ b₂ H₇
                            | cons j c w ↦ λ q₄ H₇. J ℕ (suc j) (λ k₁ q₄'. (a₃ : A) (b₃ : A) (c₁ : A) (w₁ : Vec A j) (H₈ : Bl (suc (suc k₁)) (cons (suc k₁) a₃ (cons k₁ b₃ (J ℕ (suc j) (λ k' _. Vec A k') (cons j c₁ w₁) k₁ q₄')))) → ℕ)
                           (λ t₃ H₅. suc (H₅.1.0 j refl)) k q₄ t₂ H₄')
                           (λ u' H₈. suc (H₈.1.0 j refl)) k q₅ u H₇)
                         (λ a₂ b₂ u₁ H₆. (elim u₁ as (λ y₄ u₄. (q₄ : Id ℕ y₄ k) (H₇ : Bl (suc (suc k)) (cons (suc k) a₂ (cons k b₂ (J ℕ y₄ (λ k' _. Vec A k') u₄ k q₄)))) → ℕ)
                         n° q₃ a₁ b u H₅ ]) refl H₄)
                        (λ e' _. (H₇ : L.Below {0} PL (suc (suc k)) (l1 k (J ℕ (suc (suc j)) (λ i _. L i) (l1 j u) (suc k) e'))) → ℕ)
                        (λ H₄'. J ℕ (suc j) (λ k' q'. (t₃ : L (suc j)) (H₅ : L.Below {0} P (suc (suc k')) (l1 k' (J ℕ (suc (suc j)) (λ z _. L z) (l1 j t₃) (suc k') (ℕ.ap_suc (suc j) k' q')))) → ℕ)
                        (λ H₇. J ℕ (suc j) (λ w' e'. (u' : L (suc j)) (H₈ : L.Below {0} PL (suc (suc w')) (l1 w' (J ℕ (suc (suc j)) (λ i _. L i) (l1 j u') (suc w') (ℕ.ap_suc (suc j) w' e')))) → ℕ)
                        q₃ α₂) H₄ ]) refl H₃)
                        q₄ α₂) H₆ ]) refl H₅)
                      J' (Id ℕ (suc (suc j)) (suc k)) (ℕ.ap_suc (suc j) k q₄) (λ e' _. (H₄' : L.Below {0} P (suc (suc k)) (l1 k (J ℕ (suc (suc j)) (λ z _. L z) (l1 j t₂) (suc k) e'))) → ℕ)
                     (λ q₅ α₂. J' (Id ℕ (suc (suc j)) (suc k)) (ℕ.ap_suc (suc j) k q₅)
                     [ nil ↦ λ q₃ H₅. J ℕ zero (λ n₁ q₃'. (a₂ : A) (H₆ : Bl (suc n₁) (cons n₁ a₂ (J ℕ zero (λ k' _. Vec A k') nil n₁ q₃'))) → ℕ) (λ a₂ H₆. zero) n° q₃ a₁ H₅
                     | cons k b u ↦ λ q₃ H₅. J ℕ (suc k) (λ n₁ q₃'. (a₂ : A) (b₂ : A) (u₁ : Vec A k) (H₆ : Bl (suc n₁) (cons n₁ a₂ (J ℕ (suc k) (λ k' _. Vec A k') (cons k b₂ u₁) n₁ q₃'))) → ℕ)
                    "call {id} in member {caller} of member {of}: {}",
                    "{what}:\n{text}\n  wanted: {wanted}\n  it is:  {ends_in}"
                    bar.map_or(String::new(), |b| format!(" ({b:?})"))
                    pairs.join(", ")
                  (λ a₁ t₁ H₄. (elim t₁ as (λ y₃ t₃. (q₃ : Id ℕ y₃ n°) (H₅ : Bl (suc n°) (cons n° a₁ (J ℕ y₃ (λ k _. Vec A k) t₃ n° q₃))) → ℕ)
                  [ l0 j ↦ λ q₃ H₄. J' ℕ (suc c₂) (λ j' q'. (H₅ : Bl (suc c₂) (l1 (suc c₂) (J ℕ j' (λ k _. L k) (l0 j') (suc c₂) q'))) → ℕ) (λ H₅. suc c₂) j q₃ H₄
                  [ l0 j ↦ λ q₃ H₄. J' ℕ (suc k) (λ j' q'. (H₅ : L.Below {0} P (suc (suc k)) (l1 k (J ℕ j' (λ z _. L z) (l0 j') (suc k) q'))) → ℕ) (λ H₅. zero) j q₃ H₄
                  m q₂ a t H₃)
                  | l1 j t₂ ↦ λ q₃ H₄. J' ℕ (suc c₂) (λ j' q'. (t₄ : L j') (H₅ : Bl (suc c₂) (l1 (suc c₂) (J ℕ j' (λ k _. L k) (l1 j' t₄) (suc c₂) q'))) → ℕ) (λ t₄ H₅. H₅.1.0 c₂ refl) j q₃ t₂ H₄ ]) refl H₃)
                  | l1 j t₂ ↦ λ q₃ H₄. ℕ.no_confusion {0} ((H₄' : L.Below {0} P (suc (suc k)) (l1 k (J ℕ (suc (suc j)) (λ z _. L z) (l1 j t₂) (suc k) q₃))) → ℕ) (suc (suc j)) (suc k) q₃ (λ q₄ α₂.
                 [ l0 j ↦ λ q₄ H₆. J' ℕ (suc k) (λ j' e'. (H₇ : L.Below {0} PL (suc (suc k)) (l1 k (J ℕ j' (λ i _. L i) (l0 j') (suc k) e'))) → ℕ) (λ H₇. zero) j q₄ H₆
                 | l1 j u ↦ λ q₄ H₆. ℕ.no_confusion {0} ((H° : L.Below {0} PL (suc (suc k)) (l1 k (J ℕ (suc (suc j)) (λ i _. L i) (l1 j u) (suc k) q₄))) → ℕ) (suc (suc j)) (suc k) q₄
                "an emitted term names a binder that nothing above it binds"
                "call {} of member {}: {}",
                "member {}: [{barred}], calls: {calls}, called: {called}",
                )
                ));
                .iter()
                .iter()
                .map(|b| format!("{} {:?}", b.place.column, b.bar));
                .map(|c| format!("{} {:?}", c.place.column, c.does));
                call.id.0,
                call.of.0,
                columns.join(", ")
                format!(
                format!("{}{from} to {}{to}", p.from.column, p.to)
                in_a_line(block, &why, at)
                let (from, to) = (barred(p.from_barred), barred(p.to_barred));
                let (id, caller, of) = (c.call.id.0, c.caller.0, c.call.of.0);
                let (why, _, at, _) = failed.into_parts();
                let barred = |bar: Option<crate::why::Bar>| {
                let pairs: Vec<String> = c.descends.iter().map(pair).collect();
                m.unbound(term).is_empty(),
                member.0
                wrong.push(format!(
                };
               (λ t₁ H₃. (elim t₁ as (λ y₃ t₃. (q₃ : Id ℕ y₃ (suc c₂)) (H₄ : Bl (suc c₂) (l1 (suc c₂) (J ℕ y₃ (λ k _. L k) t₃ (suc c₂) q₃))) → ℕ)
               (λ t₁ H₃. (elim t₁ as (λ y₃ x₃. (q₃ : Id ℕ y₃ (suc k)) (H₄ : L.Below {0} P (suc (suc k)) (l1 k (J ℕ y₃ (λ z _. L z) x₃ (suc k) q₃))) → ℕ)
               c° q₂ t H₂')
               k q₁ t H₂ ]) refl H₁)
              (λ H₃. J' ℕ n° (λ m' q₂'. (a₁ : A) (t₁ : Vec A m') (H₄ : Bl (suc n°) (J ℕ (suc m') (λ k _. Vec A k) (cons m' a₁ t₁) (suc n°) (ℕ.ap_suc m' n° q₂'))) → ℕ)
              (λ t' H₅. (elim t' as (λ z z'. (q₄ : Id ℕ z (suc k)) (H₆ : L.Below {0} PL (suc (suc k)) (l1 k (J ℕ z (λ j _. L j) z' (suc k) q₄))) → ℕ)
              c° q₃ t H₄)
              q₁ α) H₂ ]) refl H₁)
             [ nil ↦ λ q₂ h₁. J ℕ zero (λ m' _. (a₁ : A) (h₂ : (n¹ : ℕ) → Id ℕ m' (suc n¹) → A) → A) (λ a₁ h₂. a₁) m q₂ a h₁
             | cons k b u ↦ λ q₂ h₁. J ℕ (suc k) (λ m' _. (a₁ : A) (b₁ : A) (u₁ : Vec A k) (h₂ : (n¹ : ℕ) → Id ℕ m' (suc n¹) → A) → A) (λ a₁ b₁ u₁ h₂. h₂ k refl) m q₂ a b u h₁ ]) refl h)
            "  f{i} : ℕ → ℕ → ℕ → ℕ\n  f{i} zero zero zero = zero\n  f{i} (suc a) (suc b) (suc c) = zero\n"
            "  g : ℕ → ℕ → ℕ\n  g zero b = zero\n  g (suc a) zero = zero\n  g (suc a) (suc b) = plus (h a) (h b)\n  h : ℕ → ℕ\n  h zero = zero\n  h (suc n) = g n n",
            "  g : ℕ → ℕ\n  g n = zero",
            "  g : ℕ → ℕ\n  g zero = zero\n  g (suc n) = g (suc (suc n))",
            "an emitted term names a binder that nothing above it binds"
            "at call 0: NoChoiceServes call 0 in member 40 of member 41: 0 to 0; call 1 in member 40 of member 41: 1 to 0",
            "at call 0: NotStructural call 0 of member 40: 0 Neither",
            "at member 40: NoRecursionVariable member 40: [], calls: false, called: false",
            (λ H₂'. J ℕ (suc k) (λ c' q'. (t₁ : L (suc k)) (H₃ : L.Below {0} P (suc c') (J ℕ (suc (suc k)) (λ z _. L z) (l1 k t₁) (suc c') (ℕ.ap_suc (suc k) c' q'))) → ℕ)
            )
            )
            );
            assert!(
            barred,
            called,
            calls,
            calls.iter().map(call).collect::<Vec<String>>().join("; ")
            Ended::Refused(failed) => failed.into_parts().0.name().to_owned(),
            Ended::Refused(failed) => refusal(&failed.into_parts().0).to_owned(),
            Ended::Refused(failed) => {
            Ended::Stopped(_) => "a stop".to_owned(),
            Ended::Stopped(_) => "a stop".to_owned(),
            Ended::Stopped(_) => "a stop".to_owned(),
            Err(why) => wrong.push(format!("{name}: {why}")),
            format!(
            format!(
            if ends_in != wanted {
            J' (Id ℕ (suc m) (suc n°)) (ℕ.ap_suc m n° q₂) (λ e' _. (H₃ : Bl (suc n°) (J ℕ (suc m) (λ k _. Vec A k) (cons m a t) (suc n°) e')) → ℕ)
            let barred = barred
            let barred = barred.join(", ");
            let barred: Vec<String> = barred.collect();
            let call = |c: &crate::why::Pulls<M>| {
            let columns = columns
            let columns: Vec<String> = columns.collect();
            let ends_in = the_block_ends_in(text);
            let pair = |p: &crate::why::Across<M>| {
            m.unbound(&made).is_empty(),
            member,
            Ok(statements) => wrong.push(format!("{name}: {statements} statements")),
            Ok(statements) if statements >= 3 => {}
            q₁ α) H₂ ]) refl H₁)
            r##"-- 'last', turned: of a field and a bare copy the COPY is solved (n° ≔ m; a, t, h stay); the inner split's m ≔ suc k is a step at no copy and binds a, b, u, h again
            r##"-- the clauses, stated of the compiler's term
            r##"-- the clauses, stated of the compiler's term
            r##"-- the clauses, stated of the compiler's term
            r##"-- written by hn-terms by 11.6 and 11.8: ind t, Δ₂ = b bound again by position; the part 'g b' of an infinitary field: pr = h applied to b
            r##"abbrev agree : (A : Type 0) (n : ℕ) (x : Vec A (suc n)) → Id A (last A n x) (last·hand A n x)
            r##"abbrev agree : (p : ℕ × ℕ) (x : R2 p) → Id ℕ (f p x) (f·hand p x)
            r##"abbrev c-1 : (m : ℕ) → Id ℕ (size m (var m)) zero
            r##"abbrev c-1 : (x : ℕ) (v : D x) → Id ℕ (f x (ds v)) (f x v)
            r##"abbrev c-1 : (x : ℕ) → Id ℕ (f x zero) zero
            r##"abbrev c-1 : (x : ℕ) → Id ℕ (f x zero) zero
            r##"abbrev c1 : (c : ℕ) (d : L (suc c)) → Id ℕ (g c zero d) zero
            r##"abbrev c1 : (c : ℕ) → Id ℕ (f c zero (l0 (suc c))) (suc c)
            r##"abbrev c1 : Id Bool (ev zero) true
            r##"abbrev cl-1 : (A : Type 0) (a : A) → Id A (last A zero (cons zero a nil)) a
            r##"abbrev cl-1 : (a : ℕ) → Id (Le2 a (suc a)) (sd a (suc a) (lr (suc a))) (ls a a (lr a))
            r##"abbrev cl-1 : (a b : ℕ) → Id ℕ (f (a , b) (r0 a b)) zero
            r##"abbrev cl-1 : (c : ℕ) → Id ℕ (g c (l0 (suc c))) zero
            r##"abbrev cl-1 : (c : ℕ) → Id ℕ (g2 c (l0 (suc c))) zero
            r##"abbrev cl-1 : (c : ℕ) → Id ℕ (g2 c (l0 (suc c))) zero
            r##"abbrev cl-1 : (c b : ℕ) → Id ℕ (f c (r0 (suc c , b))) b
            r##"abbrev cl-1 : (d : D2 zero) → Id ℕ (fh zero d) zero
            r##"abbrev cl-1 : (n : ℕ) → Id ℕ (ack zero n) (suc n)
            r##"abbrev cl-1 : (x y : ℕ) → Id ℕ (f3 x y (e0 (suc x) y)) zero
            r##"abbrev d1 : (n : ℕ) (t : Tree) (r : Row n) → Id ℕ (first (node (suc n) (more n (held t) r))) (suc (first t))
            r##"abbrev m1 : (n : ℕ) (f : Forest) → Id ℕ (sizeT (node n f)) (suc (sizeF f))
            r##"abbrev mutual
            r##"abbrev mutual
            r##"abbrev mutual
            r##"abbrev P : (y : ℕ) → L y → Type 0
            r##"abbrev pub ack : ℕ → ℕ → ℕ
            r##"abbrev pub ack : ℕ → ℕ → ℕ
            r##"abbrev pub ack·hand : ℕ → ℕ → ℕ
            r##"abbrev pub ack·hand : ℕ → ℕ → ℕ
            r##"abbrev pub dp : T → ℕ → ℕ
            r##"abbrev pub f : (a : ℕ) → D a a → ℕ
            r##"abbrev pub f : (a b : ℕ) → L b → ℕ
            r##"abbrev pub f : (c : ℕ) → D (suc c) → ℕ
            r##"abbrev pub f : (c n : ℕ) → L (suc c) → ℕ
            r##"abbrev pub f : (p : ℕ × ℕ) → R2 p → ℕ
            r##"abbrev pub f : (x : ℕ) → D x → ℕ
            r##"abbrev pub f : {n : ℕ} → Q n → ℕ
            r##"abbrev pub f : ℕ → ℕ → ℕ
            r##"abbrev pub f : ℕ → ℕ → ℕ
            r##"abbrev pub f3 : (x y : ℕ) → D3 (suc x) y → ℕ
            r##"abbrev pub f3·hand : (x y : ℕ) → D3 (suc x) y → ℕ
            r##"abbrev pub fh : (k : ℕ) → D2 k → ℕ
            r##"abbrev pub fh·hand : (k : ℕ) → D2 k → ℕ
            r##"abbrev pub first : Tree → ℕ
            r##"abbrev pub f·hand : (c : ℕ) → D (suc c) → ℕ
            r##"abbrev pub f·hand : (c n : ℕ) → L (suc c) → ℕ
            r##"abbrev pub f·hand : (p : ℕ × ℕ) → R2 p → ℕ
            r##"abbrev pub f·hand : (x : ℕ) → D x → ℕ
            r##"abbrev pub f·hand : ℕ → ℕ → ℕ
            r##"abbrev pub f·hand : ℕ → ℕ → ℕ
            r##"abbrev pub g : (c : ℕ) → L (suc c) → ℕ
            r##"abbrev pub g : (c n : ℕ) → L (suc c) → ℕ
            r##"abbrev pub g2 : (c : ℕ) → L (suc c) → ℕ
            r##"abbrev pub g2 : (c : ℕ) → L (suc c) → ℕ
            r##"abbrev pub g·hand : (c : ℕ) → L (suc c) → ℕ
            r##"abbrev pub hs : (n : ℕ) → Holds n → ℕ
            r##"abbrev pub last : (A : Type 0) (n : ℕ) → Vec A (suc n) → A
            r##"abbrev pub merge : List ℕ → List ℕ → List ℕ
            r##"abbrev pub merge·hand : List ℕ → List ℕ → List ℕ
            r##"abbrev pub P : (y : ℕ) → L y → Type 0
            r##"abbrev pub PL : (y : ℕ) → L y → Type 0
            r##"abbrev pub sd : (a c : ℕ) → Le2 (suc a) c → Le2 a c
            r##"abbrev pub sd·hand : (a c : ℕ) → Le2 (suc a) c → Le2 a c
            r##"abbrev pub size : (n : ℕ) → Tm n → ℕ
            r##"abbrev pub size·hand : (n : ℕ) → Tm n → ℕ
            r##"abbrev pub tabulate : {A : Type 0} {n : ℕ} → (Fin n → A) → Vec A n
            r##"abbrev pub tabulate·hand : {A : Type 0} {n : ℕ} → (Fin n → A) → Vec A n
            r##"abbrev pub the : (A : Type 0) → A → A
            r##"abbrev pub the : (A : Type 0) → A → A
            r##"abbrev pub the : (A : Type 0) → A → A
            r##"agree : (a c : ℕ) (x : Le2 (suc a) c) → Id (Le2 a c) (sd a c x) (sd·hand a c x)
            r##"agree : (c : ℕ) (v : L (suc c)) → Id ℕ (g2 c v) (g2·hand c v)
            r##"agree : (c : ℕ) (x : D (suc c)) → Id ℕ (f c x) (f·hand c x)
            r##"agree : (c : ℕ) (x : L (suc c)) → Id ℕ (g c x) (g·hand c x)
            r##"agree : (c : ℕ) (x : L (suc c)) → Id ℕ (g2 c x) (g2·hand c x)
            r##"agree : (c n : ℕ) (d : L (suc c)) → Id ℕ (f c n d) (f·hand c n d)
            r##"agree : (c n : ℕ) (d : L (suc c)) → Id ℕ (g c n d) (g·hand c n d)
            r##"agree : (k : ℕ) (d : D2 k) → Id ℕ (fh k d) (fh·hand k d)
            r##"agree : (n : ℕ) (x : Tm n) → Id ℕ (size n x) (size·hand n x)
            r##"agree : (t : T) (b : ℕ) → Id ℕ (dp t b) (dp·hand t b)
            r##"agree : (x : ℕ) (d : D x) → Id ℕ (f x d) (f·hand x d)
            r##"agree : (x y : ℕ) (v : D3 (suc x) y) → Id ℕ (f3 x y v) (f3·hand x y v)
            r##"agree : (x₁ x₂ : ℕ) → Id ℕ (ack x₁ x₂) (ack·hand x₁ x₂)
            r##"agree : (x₁ x₂ : ℕ) → Id ℕ (f x₁ x₂) (f·hand x₁ x₂)
            r##"agree : (x₁ x₂ : ℕ) → Id ℕ (f x₁ x₂) (f·hand x₁ x₂)
            r##"agree-ack : (z1· : ℕ) (z2· : ℕ) → Id (ℕ) (ack z1· z2·) (ack·hand z1· z2·)
            r##"agree-merge : (z1· : List ℕ) (z2· : List ℕ) → Id (List ℕ) (merge z1· z2·) (merge·hand z1· z2·)
            r##"agree-tabulate : (A : Type 0) (n : ℕ) (z1· : Fin n → A) → Id (Vec A n) (tabulate {A = A} {n = n} z1·) (tabulate·hand {A = A} {n = n} z1·)
            r##"cl-1 : (b : ℕ) → Id ℕ (dp lf b) b
            r##"cl-1 : Id {0} Bool (even zero) true
            r##"mod _ (A : Type 0) where
            r##"mod _ (k : ℕ → ℕ) where
            r##"mod _ (k : ℕ → ℕ) where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub data ℕ : Type 0 where
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            r##"pub mod Prelude
            }
            }
            };
            };
           (λ e' _. (H₄ : L.Below {0} PL (suc c°) (J ℕ (suc (suc k)) (λ j _. L j) (l1 k t) (suc c°) e')) → ℕ)
           (λ H₄. J ℕ (suc k) (λ w' e'. (t' : L (suc k)) (H₅ : L.Below {0} PL (suc w') (J ℕ (suc (suc k)) (λ j _. L j) (l1 k t') (suc w') (ℕ.ap_suc (suc k) w' e'))) → ℕ)
           (λ l'' h''. ls a° m' (h'' a° m' refl refl)) c° q2' l' h') n q1 m l h q2 ]) a c refl refl
           [ l0 k ↦ λ q₁ H₂. J' ℕ (suc c₂) (λ k' q'. (H₃ : Bl (suc c₂) (J ℕ k' (λ k'' _. L k'') (l0 k') (suc c₂) q')) → ℕ) (λ H₃. h (suc c₂) (l0 (suc (suc c₂)))) k q₁ H₂
           q₂ α) H₃ ]) refl H₂) y q y' H) (suc c) v c refl
           | l1 k t ↦ λ q₁ H₂. J' ℕ (suc c₂) (λ k' q'. (t₁ : L k') (H₃ : Bl (suc c₂) (J ℕ k' (λ k'' _. L k'') (l1 k' t₁) (suc c₂) q')) → ℕ)
          ((elim t as (λ y t'. (q₂ : Id ℕ y m) (h₁ : (n¹ : ℕ) → Id ℕ m (suc n¹) → A) → A)
          (J ℕ (suc k) (λ c₁ q'. ℕ) (suc (h k refl)) c° q'') q α) ]) c refl
          (λ t' h₂'. h₂' n° h° refl) m q t h₂ ]) n h refl ]) d
          J' (Id ℕ (suc (suc k)) (suc c°)) (ℕ.ap_suc (suc k) c° q₂) (λ e' _. (H₂' : L.Below {0} P (suc c°) (J ℕ (suc (suc k)) (λ z _. L z) (l1 k t) (suc c°) e')) → ℕ)
          n° q₁)
         (λ c₂' t₂ h₂. h₂ (suc c°') refl) c₁ q' c₂ t₁ h₁) (p.0) (p.1) t h c° q ]) c refl
         (λ t'' h''. suc (h'' x° y° refl refl)) b' q₂' t' h')
        "11.9 (ii): a parameter column at two positions, and a reach (fx MutualFunctions, sizeT / sizeF)",
        "11.9 (ii): a reach in each member (fx MutualFunctions, sizeT / sizeF, at no parameter)",
        "11.9 (ii): an index in each member (fx MutualFunctions, dE / dO)",
        "11.9 (ii): several members at one sort (fx SeveralFunctionsOfAMutualBlockMatchOnOneType, sum-tree and its three)",
        "11.9.3, 1: two data types in one block",
        "11.9.3, 3 (a): the members' fixed parameters differ",
        "11.9.3, 3: a fixed parameter beside a parameter column",
        "11.9.3, 5: motives in two universes",
        "11.9.8: a member's own call that repeats at y and descends beneath (fx MutualMemoBeneathSharedRoot)",
        "a call descends only from a column on which its caller cannot recurse: a variable in some clause, and no Below",
        "a call descends only to a column at which its callee writes no constructor",
        "a call descends only to a column of its callee's before which another is matched in every clause, at a type with no Below",
        "a call into a member at a column from which that member's own call cannot descend",
        "a member that matches nothing, calls the block and is called by it",
        "a member that matches nothing, which nothing calls; no call is at fault",
        "a member that matches nothing, which the block calls",
        "a member whose one column with a constructor has a variable in some clause, at a type with no Below",
        "a member's call of itself and its call of a sibling descend from two columns",
        "at call 0: NoChoiceServes call 0 in member 0 of member 1: 0 (NoBelow { closed_by: Mutual, in_every_clause: false }) to 0",
        "at call 0: NoChoiceServes call 0 in member 0 of member 1: 0 to 0 (NoConstructor)",
        "at call 0: NoChoiceServes call 0 in member 0 of member 1: 0 to 0, 1 to 1; call 1 in member 1 of member 0: 0 to 1, 1 to 0",
        "at call 0: NoChoiceServes call 0 in member 0 of member 1: 0 to 0; call 1 in member 0 of member 0: 1 to 1",
        "at call 0: NoChoiceServes call 0 in member 0 of member 1: 0 to 0; call 1 in member 0 of member 1: 1 to 0",
        "at call 0: NoChoiceServes call 0 in member 0 of member 1: 0 to 0; call 1 in member 1 of member 1: 1 to 1",
        "at call 1: NoChoiceServes call 1 in member 1 of member 0: 1 to 1 (NoBelow { closed_by: Mutual, in_every_clause: true })",
        "at call 1: NotStructural call 1 of member 0: 0 Neither",
        "at call 1: NotStructural call 1 of member 0: 0 Neither",
        "at call 2: NotStructural call 2 of member 1: 1 Neither",
        "at member 0: NoRecursionVariable member 0: [0 NoBelow { closed_by: Mutual, in_every_clause: false }], calls: false, called: false",
        "at member 0: NoRecursionVariable member 0: [], calls: false, called: false",
        "at member 0: NoRecursionVariable member 0: [], calls: false, called: true",
        "at member 1: NoRecursionVariable member 1: [], calls: false, called: false",
        "at member 1: NoRecursionVariable member 1: [], calls: true, called: true",
        "at member 2: NoRecursionVariable member 2: [], calls: false, called: false",
        "att-hits M3c, base: two parameter columns, the second's type naming the first",
        "att-law2.NI-ind-in-ind",
        "att-law2.NR-rec-in-ind",
        "B.B3l",
        "B.M5",
        "B.N2",
        "B.N2l",
        "B.P1",
        "B.R3l.g-field-over-a-copy",
        "B.R3l.sd-binder-at-a-copy-after-field",
        "deep at a mutual signature",
        "each call has its pairs of eligible columns, and no tuple serves both",
        "H.E6l-rec-at-suc-depth-two",
        "H.infinitary-field",
        "IndexLeaf",
        "IndexLeaf",
        "MutualBlock",
        "MutualBlock",
        "MutualBlock",
        "MutualBlock",
        "no call at all, and a member that matches nothing",
        "NotStructural",
        "NotStructural",
        "NotStructural",
        "of two calls that pass no part, the first in the text",
        "ParametersInTheReach",
        "ParametersInTheReach",
        "R.18.3-MutualBlock-two-data-types (the harness's text: its calls descend nowhere, so 11.9.2 refuses first)",
        "R.21.2.22-index-variable-in-ps",
        "R.21.2.22-neutral-index-no-parameter",
        "R.21.2.22-neutral-index-over-ps",
        "R.21.2.26-pattern-sent-to-another-variable",
        "R.21.2.6-call-descends-on-a-blank",
        "R.21.2.8-parameter-in-the-reach",
        "S.st-rec-T8",
        "the second member's call of itself passes no part; it repeats where no constructor is written, which is no column to recurse on",
        "the second member's call of the first passes no part of its clause's pattern; the first member's call is blameless",
        "the third member matches nothing; the first two are blameless",
        "two calls in one member descend from two columns; the third call is dropped",
        "W.walk-1-W3",
        "W6.p42b-tabulate",
        "W6.p45-ack",
        "W6.p60-merge",
        "walk4.F3-term",
        "walk4.R2-term",
        "walk4.U14-term",
        "walk4.Vhyp-term",
        "walk4.Xrec-term",
        "walk5.x6-own-case-component",
        "walk5.x7-rec-at-index",
        "X.TR24-tm-bare-index",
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
        &[r##"data ℕ : Type 0 where
        &[r##"data ℕ : Type 0 where
        &[r##"data ℕ : Type 0 where
        &[r##"data ℕ : Type 0 where
        &[r##"data ℕ : Type 0 where
        &[r##"data ℕ : Type 0 where
        &[r##"data ℕ : Type 0 where
        &[r##"data ℕ : Type 0 where
        &[r##"data ℕ : Type 0 where
        &[r##"data ℕ : Type 0 where
        &[r##"data ℕ : Type 0 where
        (
        (
        (
        (J ℕ m (λ n₁ _. A)
        (None, None) => "neither a member nor a call".to_owned(),
        (None, Some(call)) => format!("call {}", call.id.0),
        (Some(f), _) => format!("member {}", f.id.0),
        (λ d₁ H₁. (elim d₁ as (λ y₂ d₂. (q₁ : Id ℕ y₂ (suc c₂)) (H₂ : Bl (suc c₂) (J ℕ y₂ (λ k _. L k) d₂ (suc c₂) q₁)) → ℕ)
        (λ m' l' h' q2'. J ℕ (suc m') (λ c₁ _. (l'' : Le2 (suc a°) m') (h'' : (a¹ c¹ : ℕ) (r1 : Id ℕ (suc a°) (suc a¹)) (r2 : Id ℕ m' c¹) → Le2 a¹ c¹) → Le2 a° c₁)
        (λ q₃ α. J' (Id ℕ (suc (suc k)) (suc c°)) (ℕ.ap_suc (suc k) c° q₃)
        ),
        ),
        ),
        );
        );
        .collect();
        .map(|s| s.0.as_str())
        // Calls three deep through the sorts of a signature, of a function alone and in a block.
        // Less its hand term, an `elim … as P Q [ … ]` with a motive for each sort, which the reader does not take.
        // Less its hand term, whose `elim … as` the reader does not take.
        // Less its hand term, whose `elim … as` the reader does not take.
        [ nil ↦ λ q₁ H₂. ℕ.no_confusion {0} ((H₃ : Bl (suc n°) (J ℕ zero (λ k _. Vec A k) nil (suc n°) q₁)) → ℕ) zero (suc n°) q₁ H₂
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        _ => "another refusal",
        _ => String::new(),
        assert!(
        assert_eq!(run(files), Err((*why).to_owned()), "{name}");
        assert_eq!(the_block_ends_in(&format!("{before}{last}")), line);
        before += &format!(
        Err(format!("these do not hold: {}", fail.join(" ")))
        Err(line) => line,
        for (text, wanted) in [(block, *line), (mended, "admitted")] {
        for term in &made {
        J' (Id ℕ (suc (suc k)) (suc c°)) (ℕ.ap_suc (suc k) c° q'') (λ e' _. ℕ)
        let made = tree::compile(m, f).map_err(|ended| match ended {
        let made = tree::compile_block(m, block).map_err(|ended| match ended {
        match run(files) {
        Ok(()) => "admitted, and a clause does not hold of the term".to_owned(),
        Ok(()) if p.statements.iter().all(|holds| holds.1) => "admitted".to_owned(),
        Ok(made)
        Ok(made)
        Ok(p.statements.len())
        p.read(file, &serve, &mut compile)?;
        q α) ]) n refl
        r##"abbrev f : ℕ → ℕ
        r##"abbrev f : ℕ → ℕ
        r##"abbrev f : ℕ → ℕ
        r##"abbrev g : ℕ → ℕ
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        r##"abbrev mutual
        tree::compile(m, f).map_err(|_| "a function before the block is not admitted".to_owned())
        tree::compile_block(m, block).map_err(|ended| match ended {
        Why::IndexLeaf { .. } => "IndexLeaf",
        Why::NoChoiceServes { calls } => {
        Why::NoRecursionVariable {
        Why::NotStructural { .. } => "NotStructural",
        Why::NotStructural { call, columns, .. } => {
        Why::ParametersInTheReach { .. } => "ParametersInTheReach",
        y q d' H) (suc c°) d° c° refl ]) c d
        | cons m a t ↦ λ q₁ H₂. ℕ.no_confusion {0} ((H₃ : Bl (suc n°) (J ℕ (suc m) (λ k _. Vec A k) (cons m a t) (suc n°) q₁)) → ℕ) (suc m) (suc n°) q₁ (λ q₂ α.
        }
        }
        }
        }
        }
        }
        } => {
        })
        })?;
        })?;
      (λ a' _. (b' : ℕ) (t' : D3 a' b') (h' : (x₁ y₁ : ℕ) → Id ℕ a' (suc x₁) → Id ℕ b' y₁ → ℕ) (q₂' : Id ℕ b' y°) → ℕ)
      (λ b' t' h' q₂'. J' ℕ y° (λ b'' _. (t'' : D3 (suc x°) b'') (h'' : (x₁ y₁ : ℕ) → Id ℕ (suc x°) (suc x₁) → Id ℕ b'' y₁ → ℕ) → ℕ)
      (λ c₁ c₂ c°' q'. J' ℕ (suc c°') (λ c' _. (c₂' : ℕ) → ℕ) (λ c₂'. c₂') c₁ q' c₂) (p.0) (p.1) c° q
      (λ c₁ c₂ t₁ h₁ c°' q'. J' ℕ (suc c°') (λ c' _. (c₂' : ℕ) (t₂ : D (suc c')) (h₂ : (c''' : ℕ) → Id ℕ (suc c') (suc c''') → ℕ) → ℕ)
      (λ x₁ H₁. (elim x₁ as (λ y₂ x₂. (q₁ : Id ℕ y₂ (suc n°)) (H₂ : Bl (suc n°) (J ℕ y₂ (λ k _. Vec A k) x₂ (suc n°) q₁)) → ℕ)
      [ d0 m ↦ λ n° h° q. J' ℕ (suc n°) (λ m' _. ℕ) (h° (d0 n°)) m q
      [ l0 k ↦ λ c₂ q. J' ℕ (suc c₂) (λ k' _. ℕ) (h (suc c₂) (l0 (suc (suc c₂)))) k q
      [ l0 k ↦ λ c₂ q. J' ℕ (suc c₂) (λ k' _. ℕ) (suc c₂) k q
      [ l0 k ↦ λ q₁ H₂. J' ℕ (suc c°) (λ k' q'. (H₃ : L.Below {0} P (suc c°) (J ℕ k' (λ z _. L z) (l0 k') (suc c°) q')) → ℕ) (λ H₃. zero) k q₁ H₂
      [ zero ↦ h (suc zero)
      [ zero ↦ h zero
      [ zero ↦ h zero
      a q₁ b t h q₂ ]) x y refl refl
      J' (Id ℕ (suc m) (suc n°)) (ℕ.ap_suc m n° q₁) (λ e' _. A)
      J' ℕ (suc c₂) (λ y₁ _. (d₁ : L y₁) (H₁ : Bl y₁ d₁) → ℕ)
      y q x H) (suc n) v n refl
      | d1 m (t → h₂) ↦ λ n° h° q. J' ℕ (suc n°) (λ m' _. (t' : D2 m') (h₂' : (n₁ : ℕ) (h₁ : D2 n₁ → ℕ) → Id ℕ m' (suc n₁) → ℕ) → ℕ)
      | l1 k (t → h₂) ↦ λ c₂ q. J' ℕ (suc c₂) (λ k' _. (t' : L k') (h₂' : (c₃ : ℕ) (q₃ : Id ℕ k' (suc c₃)) → ℕ) → ℕ) (λ t' h₂'. h₂' c₂ refl) k q t h₂ ]) c° refl ]) c d
      | l1 k (t → h₂) ↦ λ c₂ q. J' ℕ (suc c₂) (λ k' _. (t' : L k') (h₂' : (c₃ : ℕ) (q₃ : Id ℕ k' (suc c₃)) → ℕ) → ℕ) (λ t' h₂'. suc (h₂' c₂ refl)) k q t h₂ ]) c° refl
      | l1 k t ↦ λ q₁ H₂. ℕ.no_confusion {0} ((H₂' : L.Below {0} P (suc c°) (J ℕ (suc (suc k)) (λ z _. L z) (l1 k t) (suc c°) q₁)) → ℕ) (suc (suc k)) (suc c°) q₁ (λ q₂ α.
      | suc (m → k) ↦ plus k (h (suc m)) ] ]) x₁
      | suc (m → k) ↦ plus k (h (suc m)) ] ]) x₁
      | suc (n → h₂) ↦ h h₂ ] ]) x₂
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (λ x₁ H₁. (elim x₁ as (λ y₂ x₂. (q₁ : Id ℕ y₂ (suc c°)) (H₂ : L.Below {0} P (suc c°) (J ℕ y₂ (λ k _. L k) x₂ (suc c°) q₁)) → ℕ)
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    [ l0 k ↦ λ q₂ H₃. J' ℕ (suc c°) (λ k' e'. (H₄ : L.Below {0} PL (suc c°) (J ℕ k' (λ j _. L j) (l0 k') (suc c°) e')) → ℕ) (λ H₄. zero) k q₂ H₃
    ] {
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
    assert_eq!(the_block_ends_in(block), "at member 2: MutualBlock ");
    base : T3
    end : Row zero
    esuc : (n : ℕ) → Odd n → Even (suc n)
    ezero : Even zero
    f : (u : FF) (v : QF u) → Wq FF QF u v → ℕ → ℕ
    f u v (qs t) n = g u v t (suc n)
    f u v qz n = n
    fc : Tr → Fo → Fo
    fcons : Tree A → Forest A → Forest A
    fcons : Tree → Forest → Forest
    fcons : Tree → Forest → Forest
    fcons : Tree → Forest → Forest"##,
    fn : Fo
    fnil : Forest
    fnil : Forest
    fnil : Forest
    fnil : Forest A
    for (last, line) in [
    for (name, files) in ADMITTED {
    for (name, why, files) in REFUSED {
    for (what, block, line, mended) in NO_TUPLE {
    for file in files {
    for i in 0..40 {
    format!("at {stands}: {} {data}", why.name())
    g : (u : FF) (v : QF u) → Wq FF QF u v → ℕ → ℕ
    g u v (qs t) n = f u v t n
    g u v qz n = zero
    held : Tree → Held"##,
    if fail.is_empty() {
    J' ℕ (suc n°) (λ y₁ _. (x₁ : Vec A y₁) (H₁ : Bl y₁ x₁) → ℕ)
    let block = r##"abbrev mutual
    let data = match why {
    let fail: Vec<&str> = (p.statements.iter().filter(|s| !s.1))
    let member = block.iter().find(|f| f.at == at);
    let mut before = "abbrev mutual\n".to_owned();
    let mut calls = (block.iter().flat_map(|f| &f.clauses)).flat_map(|clause| &clause.calls);
    let mut compile = |m: &mut Model, f: &Function<M>| {
    let mut compile = |m: &mut Model, f: &Function<M>| {
    let mut p = Program::new();
    let mut p = Program::new();
    let mut wrong = Vec::new();
    let mut wrong = Vec::new();
    let serve: Serve = Rc::new(rec::serve);
    let serve: Serve = Rc::new(rec::serve);
    let stands = match (member, calls.find(|call| call.at == at)) {
    loop : (i : 𝕀) → T3 [ i = 0 ↦ base | i = 1 ↦ base ]
    match p.read(&format!("{BLOCKS_OVER}{block}"), &serve, &mut compile) {
    match why {
    more : (n : ℕ) → Held → Row n → Row (suc n)
    nd : Fo → Tr
    node : (n : ℕ) → Row n → Tree
    node : A → Forest A → Tree A
    node : ℕ → Forest → Tree
    node : ℕ → Forest → Tree
    node : ℕ → Forest → Tree
    osuc : (n : ℕ) → Even n → Odd (suc n)
    p.compile_block = Some(Rc::new(|m, block| {
    p.compile_block = Some(Rc::new(|m, block| {
    t0 : T1
    t1 : T2 → T1
    u0 : T2
    u1 : T1 → T2 → T2
    y q x' H) (suc c) x c refl
    | l1 k t ↦ λ q₂ H₃. ℕ.no_confusion {0} ((H₃° : L.Below {0} PL (suc c°) (J ℕ (suc (suc k)) (λ j _. L j) (l1 k t) (suc c°) q₂)) → ℕ) (suc (suc k)) (suc c°) q₂
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } else {
    }));
    }));
    };
    };
    };
    };
  (λ y₃ H₂. (elim y₃ as (λ z z'. (q₂ : Id ℕ z (suc c°)) (H₃ : L.Below {0} PL (suc c°) (J ℕ z (λ k _. L k) z' (suc c°) q₂)) → ℕ)
  -- spec-b-texts/L/E6l, brought to the present form on (b) by hn-terms: Refute and Heads of the first plain split at Π Ξ. G with Ξ = H₂, applied to H₂ (7.0, 7.4, 7.7)
  -- the clauses, stated of the compiler's term
  -- the clauses, stated of the hand-written term
  [ dz ↦ elim x₁ as (λ _. ℕ) [ zero ↦ zero | suc (m → k) ↦ k ]
  [ e0 a b ↦ λ x° y° q₁ q₂. J' ℕ (suc x°) (λ a' _. (b' : ℕ) (q₂' : Id ℕ b' y°) → ℕ) (λ b' q₂'. J' ℕ y° (λ b'' _. ℕ) zero b' q₂') a q₁ b q₂
  [ l0 k ↦ λ c° q. J' ℕ (suc c°) (λ k' q'. ℕ) zero k q
  [ lf ↦ λ b'. b'
  [ lr n ↦ λ a° c° q1 q2. J' ℕ (suc a°) (λ n' q'. (q2' : Id ℕ n' c°) → Le2 a° c°) (λ q2'. J ℕ (suc a°) (λ c₁ _. Le2 a° c₁) (ls a° a° (lr a°)) c° q2') n q1 q2
  [ nil ↦ λ n° q. ℕ.no_confusion {0} A zero (suc n°) q
  [ r0 a b ↦ λ p° q. J (ℕ × ℕ) (a , b) (λ p' _. ℕ) zero p° q
  [ r0 p ↦ λ c° q. the ((c₁ c₂ c°' : ℕ) (q' : Id ℕ c₁ (suc c°')) → ℕ)
  [ var m ↦ λ n° q. J ℕ m (λ n' _. ℕ) zero n° q
  [ zero ↦ λ c° d°. (elim d° as (λ y d'. (c₂ : ℕ) (q : Id ℕ y (suc c₂)) → ℕ)
  [ zero ↦ λ c° d°. zero
  [ zero ↦ λ d°. zero
  [ zero ↦ λ n. suc n
  [ zero ↦ λ x°. zero
  [ zero ↦ λ x°. zero
  a (suc n) (t1 x) = b n x
  a (suc n) t0 = zero
  a (t1 x) (suc n) = b n x
  a (t1 x) false = zero
  a (t1 x) true = b x
  a (t1 x) true = b x
  a (t1 x) zero = zero
  a (t1 y) = zero
  a : T1 → Bool → ℕ
  a : T1 → Bool → ℕ
  a : T1 → ℕ
  a : T1 → ℕ
  a : T1 → ℕ → ℕ
  a : ℕ → T1 → ℕ
  a t0 (suc n) = zero
  a t0 = zero
  a t0 = zero
  a t0 false = zero
  a t0 true = zero
  a t0 true = zero
  a t0 zero = zero
  a y = zero
  a y false = zero
  a zero (t1 x) = zero
  a zero t0 = zero
  abbrev Bl : (y : ℕ) → Vec A y → Type 0
  abbrev c1 : (u : FF) (v : QF u) (n : ℕ) → Id ℕ (f u v qz n) n
  abbrev c2 : (u : FF) (v : QF u) (t : Wq FF QF u v) (n : ℕ) → Id ℕ (f u v (qs t) n) (g u v t (suc n))
  abbrev c3 : (u : FF) (v : QF u) (t : Wq FF QF u v) (n : ℕ) → Id ℕ (g u v (qs t) n) (f u v t n)
  abbrev cl-1 : (a : A) → Id ℕ (gl zero (cons zero a nil)) zero
  abbrev cl-1 : (a : A) → Id ℕ (gl·hand zero (cons zero a nil)) zero
  abbrev cl-2 : (a b : A) → Id ℕ (gl (suc zero) (cons (suc zero) a (cons zero b nil))) zero
  abbrev cl-2 : (a b : A) → Id ℕ (gl·hand (suc zero) (cons (suc zero) a (cons zero b nil))) zero
  abbrev cl-3 : (j : ℕ) (a b c : A) (w : Vec A j) → Id ℕ (gl (suc (suc j)) (cons (suc (suc j)) a (cons (suc j) b (cons j c w)))) (suc (gl j (cons j c w)))
  abbrev cl-3 : (j : ℕ) (a b c : A) (w : Vec A j) → Id ℕ (gl·hand (suc (suc j)) (cons (suc (suc j)) a (cons (suc j) b (cons j c w)))) (suc (gl·hand j (cons j c w)))
  abbrev mutual
  abbrev P : (y : ℕ) → Vec A y → Type 0
  abbrev pub f : (a : ℕ) → D a (k a) → ℕ
  abbrev pub gd : (x : ℕ) → D2 (k x) → ℕ
  abbrev pub gl : (n : ℕ) → Vec A (suc n) → ℕ
  abbrev pub gl·hand : (n : ℕ) → Vec A (suc n) → ℕ
  agree : (n : ℕ) (v : Vec A (suc n)) → Id ℕ (gl n v) (gl·hand n v)
  agree n v = refl"##,
  b (suc m) (u1 y r) = a (suc m) y"##,
  b (suc m) (u1 y r) = a y (suc m)"##,
  b (suc m) u0 = zero
  b (suc m) u0 = zero
  b (u1 x r) = a x true"##,
  b (u1 x r) = a x true"##,
  b (u1 x r) = zero"##,
  b (u1 x r) = zero"##,
  b : T2 → ℕ
  b : T2 → ℕ
  b : T2 → ℕ
  b : T2 → ℕ
  b : ℕ → T2 → ℕ
  b : ℕ → T2 → ℕ
  b u0 = zero
  b u0 = zero
  b u0 = zero
  b u0 = zero
  b zero (u1 y r) = zero
  b zero (u1 y r) = zero
  b zero u0 = zero
  b zero u0 = zero
  Bl y x = Vec.Below {0} A P y x
  c1 u v n = refl
  c2 u v t n = refl
  c3 u v t n = refl"##],
  cl-1 a = refl
  cl-1 a = refl
  cl-2 a b = refl
  cl-2 a b = refl
  cl-3 j a b c w = refl
  cl-3 j a b c w = refl
  cn : A → Li A → Li A
  cn : A → Li A → Li A
  cn : A → Li A → Li A
  cn : A → Li A → Li A
  cn : A → Li A → Li A
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)"##,
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)"##,
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)
  d0 : (k : ℕ) → D p k
  d0 : (k : ℕ) → D p k
  d0 : (m : ℕ) → D2 m
  d0 : (m : ℕ) → D2 m
  d1 : (k : ℕ) → D p k → D p k"##,
  d1 : (k : ℕ) → D p k → D p k"##,
  d1 : (m : ℕ) → D2 m → D2 m"##,
  d1 : (m : ℕ) → D2 m → D2 m"##,
  data Even : ℕ → Type 0 where
  data Fo : Type 0 where
  data Forest (A : Type 0) : Type 0 where
  data Forest : Type 0 where
  data Forest : Type 0 where
  data Odd : ℕ → Type 0 where
  data T1 : Type 0 where
  data T2 : Type 0 where
  data T3 : Type 0 where
  data Tr : Type 0 where
  data Tree (A : Type 0) : Type 0 where
  data Tree : Type 0 where
  data Tree : Type 0 where
  dE : (n : ℕ) → Even n → ℕ
  dE k (esuc n o) = suc (dO n o)
  dE k ezero = zero
  depth (node _ (more n (held t) r)) = suc (depth t)"##,
  depth (node _ end) = zero
  dO : (n : ℕ) → Odd n → ℕ
  dO k (osuc n e) = suc (dE n e)
  ds : D x → D x"##,
  dz : D x
  e0 : (a b : ℕ) → D3 a b
  e1 : (a b : ℕ) → D3 a b → D3 a b"##,
  ev (suc n) = od n
  ev zero = true
  even (suc n) = odd n
  even zero = true
  f (cn a t) = f t
  f (cn a t) = f t
  f (suc a) (suc b) = f (suc (suc a)) b
  f (suc a) (suc b) = f a b
  f (suc a) (suc b) = g a b
  f (suc a) (suc b) = g a b
  f (suc a) (suc b) = plus (g a) (g a)
  f (suc a) (suc b) = plus (g a) (g b)
  f (suc a) zero = g a
  f (suc a) zero = g a
  f (suc a) zero = zero
  f (suc a) zero = zero
  f (suc a) zero = zero
  f (suc a) zero = zero
  f (suc n) = f n
  f (suc n) = f n
  f (suc n) = g (cn n nl)
  f (suc n) = g (suc zero) n
  f (suc n) = g n
  f (suc n) = g n
  f (suc n) = g n
  f (suc n) = g n
  f (suc n) = g n
  f (suc n) = g n
  f (suc n) = g n
  f (suc n) = g n
  f (suc n) = g n (suc zero)
  f (suc n) = g n zero
  f (suc n) = g zero n
  f (suc n) = zero
  f : Li ℕ → ℕ
  f : Li ℕ → ℕ
  f : ℕ → Bool
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ → ℕ
  f : ℕ → ℕ → ℕ
  f : ℕ → ℕ → ℕ
  f : ℕ → ℕ → ℕ
  f : ℕ → ℕ → ℕ
  f : ℕ → ℕ → ℕ
  f : ℕ → ⊥ → ℕ
  f a (d0 j) = zero
  f a (d1 j t) = suc (f a t)"##,
  f n y = elim y [ ]
  f nl = zero
  f nl = zero
  f x = x
  f zero = true
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero b = zero
  f zero b = zero
  f zero b = zero
  f zero b = zero
  f zero b = zero
  f zero b = zero
  fa : (t : ℕ) → T1 → ℕ
  fa : (t : ℕ) → T1 → ℕ
  fa t (t1 b) = fb t b
  fa t (t1 b) = fb t b
  fa t t0 = t
  fa t t0 = t
  false : Bool
  false : Bool
  false : Bool
  false : Bool
  false : Bool
  false : Bool
  false : Bool
  false : Bool
  false : Bool
  false : Bool
  fb : (t : ℕ) → T2 → ℕ
  fb : (t : ℕ) → T2 → ℕ
  fb t (u1 x r) = plus (fa t x) (fb t r)"##,
  fb t (u1 x r) = plus (fa t x) (fb t u0)"##,
  fb t u0 = t
  fb t u0 = t
  fs : {n : ℕ} → Fin n → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)
  fz : {n : ℕ} → Fin (suc n)
  fz : {n : ℕ} → Fin (suc n)
  fz : {n : ℕ} → Fin (suc n)
  g (cn a t) = g t"##],
  g (cn a t) = g t"##],
  g (cn n l) = f n"##],
  g (suc a) (suc b) = f a b"##,
  g (suc a) (suc b) = f b a"##,
  g (suc a) (suc b) = g (suc (suc a)) b"##,
  g (suc a) (suc b) = g (suc (suc a)) b"##,
  g (suc a) zero = zero
  g (suc a) zero = zero
  g (suc a) zero = zero
  g (suc a) zero = zero
  g (suc m) = f m m"##,
  g (suc m) = f m m"##,
  g (suc n) = f (suc (suc n))"##,
  g (suc n) = f n
  g (suc n) = f n
  g (suc n) = f n
  g (suc n) = f n n"##,
  g (suc n) = f n n"##,
  g (suc n) = f n"##,
  g (suc n) = f n"##,
  g (suc n) = g n"##,
  g (suc n) = g n"##],
  g (suc n) = plus (f (suc n)) (g (suc (suc n)))"##,
  g (suc n) = plus (f n) (g n)"##,
  g : (A : Type 0) → Li A → ℕ
  g : Li Bool → ℕ
  g : Li ℕ → ℕ
  g : Li ℕ → ℕ
  g : ℕ → Type 0
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ → ℕ
  g : ℕ → ℕ → ℕ
  g : ℕ → ℕ → ℕ
  g : ℕ → ℕ → ℕ
  g : ℕ → ℕ → ℕ
  g : ℕ → ℕ → ℕ
  g A (cn a t) = g A t"##],
  g a (suc b) = f b"##,
  g a (suc b) = f b"##,
  g A nl = zero
  g a zero = zero
  g a zero = zero
  g n = f n"##,
  g nl = zero
  g nl = zero
  g nl = zero
  g x = zero"##,
  g zero = Bool
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero b = zero
  g zero b = zero
  g zero b = zero
  g zero b = zero
  gd x (d0 m) = zero
  gd x (d1 m t) = suc (gd x t)"##,
  gl _ (cons _ a (cons _ b (cons j c w))) = suc (gl j (cons j c w))
  gl _ (cons _ a (cons _ b nil)) = zero
  gl _ (cons _ a nil) = zero
  gl·hand n v = Vec.rec_below {0} A P (λ y x H n° q.
  holds : (n : ℕ) → Holds n"##,
  J' ℕ (suc c°) (λ y' q'. (x₁ : L y') (H₁ : L.Below {0} P y' x₁) → ℕ)
  k : Bool → ℕ
  k : ℕ → ℕ
  k false = zero"##;
  k n = n"##,
  k true = zero
  l0 : (k : ℕ) → L k
  l0 : (k : ℕ) → L k
  l0 : (n : ℕ) → L n
  l0 : (n : ℕ) → L n
  l0 : (n : ℕ) → L n
  l0 : L b
  l1 : (k : ℕ) → L k → L k"##,
  l1 : (k : ℕ) → L k → L k"##,
  l1 : (n : ℕ) → L (suc n) → L (suc (suc n))"##,
  l1 : (n : ℕ) → L (suc n) → L (suc (suc n))"##,
  l1 : (n : ℕ) → L (suc n) → L (suc (suc n))"##,
  l1 : L b → L b"##,
  lam : (n : ℕ) → Tm (suc n) → Tm n"##,
  lcons : A → List A → List A
  lf : T
  lnil : List A
  lr : (n : ℕ) → Le2 n n
  ls : (n m : ℕ) → Le2 n m → Le2 n (suc m)"##,
  nd : (ℕ → T) → T"##,
  nil  : Vec A zero
  nil  : Vec A zero
  nil : Vec A zero
  nil : Vec A zero
  nil : Vec A zero
  nl : Li A
  nl : Li A
  nl : Li A
  nl : Li A
  nl : Li A
  nodes (node n f) = trees f
  nodes : Tree → ℕ
  od (suc n) = ev n"##,
  od zero = false
  odd (suc n) = even n"##,
  odd zero = false
  P y x = (n° : ℕ) → Id ℕ y (suc n°) → ℕ
  pub data Forest : Type 0 where
  pub data Held : Type 0 where
  pub data Row : ℕ → Type 0 where
  pub data Tree : Type 0 where
  pub data Tree : Type 0 where
  pub depth : Tree → ℕ
  pub ev : ℕ → Bool
  pub even : ℕ → Bool
  pub od : ℕ → Bool
  pub odd : ℕ → Bool
  pub size : Tree → ℕ
  pub sizeF : Forest → ℕ
  pub sizes : (n : ℕ) → Row n → ℕ
  pub sizeT : Tree → ℕ
  q : Q x
  qs : Wq F Q u v → Wq F Q u v
  qz : Wq F Q u v
  r0 : (a b : ℕ) → R2 (a , b)
  r0 : (p : ℕ × ℕ) → D (p.0)
  r1 : (a b : ℕ) → R2 (a , b) → R2 (suc a , b)"##,
  r1 : (p : ℕ × ℕ) → D (suc (p.0)) → D (p.0)"##,
  sf (fc t f) n = plus (st t n) (sf f n)
  sf : Fo → ℕ → ℕ
  sf fn n = n
  size (node n r) = suc (sizes n r)
  sizeF (fcons t f) = plus (sizeT t) (sizeF f)"##,
  sizeF : ℕ → (A : Type 0) → Forest A → ℕ
  sizeF : ℕ → Forest → ℕ
  sizeF fnil = zero
  sizeF w (fcons t f) = plus (sizeT zero t) (sizeF w f)
  sizeF w A (fcons t f) = plus (sizeT A zero t) (sizeF w A f)
  sizeF w A fnil = w
  sizeF w fnil = w
  sizes _ (more n (held t) r) = plus (size t) (plus (depth t) (sizes n r))
  sizes _ end = zero
  sizeT (node n f) = suc (sizeF f)
  sizeT : (A : Type 0) → ℕ → Tree A → ℕ
  sizeT : ℕ → Tree → ℕ
  sizeT A w (node a f) = suc (sizeF w A f)
  sizeT w (node a f) = suc (sizeF w f)
  st (nd f) (suc (suc n)) = plus (suc (st (nd f) n)) (sf f n)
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
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ"##,
  sumF (fcons t f) = plus (sumT t) (sumF f)
  sumF : Forest → ℕ
  sumF fnil = zero
  sumT (node n f) = plus n (sumF f)
  sumT : Tree → ℕ
  s≤ : {m n : ℕ} → Le m n → Le (suc m) (suc n)
  s≤ : {m n : ℕ} → Le m n → Le (suc m) (suc n)"##,
  s≤ : {m n : ℕ} → Le m n → Le (suc m) (suc n)"##,
  trees (fcons t f) = suc (plus (nodes t) (trees f))
  trees : Forest → ℕ
  trees fnil = zero
  true : Bool
  true : Bool
  true : Bool
  true : Bool
  true : Bool
  true : Bool
  true : Bool
  true : Bool
  true : Bool
  true : Bool"##,
  true false : Bool"##,
  var : (n : ℕ) → Tm n
  wk  : (n : ℕ) → Tm n → Tm n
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
  zero : ℕ
  zero : ℕ
  zero : ℕ
  z≤ : {n : ℕ} → Le zero n
  z≤ : {n : ℕ} → Le zero n
  z≤ : {n : ℕ} → Le zero n
  | cons m a (t → h) ↦ λ n° q. ℕ.no_confusion {0} A (suc m) (suc n°) q (λ q₁ α.
  | ds (v → h) ↦ h ]
  | e1 a b (t → h) ↦ λ x° y° q₁ q₂. J' ℕ (suc x°)
  | l1 k (t → h) ↦ λ c° q. ℕ.no_confusion {0} ℕ (suc (suc k)) (suc c°) q (λ q'' α.
  | lam m (t → h) ↦ λ n° q. J ℕ m (λ n' _. ℕ) (suc (h (suc m) refl)) n° q ]) n refl
  | ls n m (l → h) ↦ λ a° c° q1 q2. J' ℕ (suc a°) (λ n' q'. (m' : ℕ) (l' : Le2 n' m') (h' : (a¹ c¹ : ℕ) (r1 : Id ℕ n' (suc a¹)) (r2 : Id ℕ m' c¹) → Le2 a¹ c¹) (q2' : Id ℕ (suc m') c°) → Le2 a° c°)
  | nd (g → h) ↦ λ b'. suc (h b' (suc b')) ]) b
  | r1 a b (t → h) ↦ λ p° q. J (ℕ × ℕ) (suc a , b) (λ p' _. ℕ) (suc (h (a , b) refl)) p° q ]) p refl
  | r1 p (t → h) ↦ λ c° q. the ((c₁ c₂ : ℕ) (t₁ : D (suc c₁)) (h₁ : (c''' : ℕ) → Id ℕ (suc c₁) (suc c''') → ℕ) (c°' : ℕ) (q' : Id ℕ c₁ (suc c°')) → ℕ)
  | suc (m → h) ↦ λ c° d°. (elim d° as (λ y d'. (c₂ : ℕ) (q : Id ℕ y (suc c₂)) → ℕ)
  | suc (m → h) ↦ λ c° d°. L.rec_below {0} P (λ y d' H c₂ q.
  | suc (m → h) ↦ λ y. elim y as (λ y'. ℕ)
  | suc (n → h) ↦ λ d°. (elim d° as (λ i _. (n° : ℕ) (h° : D2 n° → ℕ) (q : Id ℕ i (suc n°)) → ℕ)
  | suc (n → h) ↦ λ x°. elim x° as (λ _. ℕ)
  | suc (n → h) ↦ λ x°. elim x° as (λ _. ℕ)
  | wk m (t → h) ↦ λ n° q. J ℕ m (λ n' _. ℕ) (suc (h m refl)) n° q
"##;
#[test]
#[test]
#[test]
#[test]
#[test]
-- the clauses, stated of the emitted term: cl- at the leaf (13.9's third answer), wl- over Λ (its first two)
-- the clauses, stated of the emitted term: cl- at the leaf (13.9's third answer), wl- over Λ (its first two)
-- the clauses, stated of the emitted term: cl- at the leaf (13.9's third answer), wl- over Λ (its first two)
-- the clauses, stated of the hand-written term
-- the clauses, stated of the hand-written term
-- the clauses, stated of the hand-written term
-- the clauses, stated of the hand-written term
-- the clauses, stated of the hand-written term
-- the clauses, stated of the hand-written term
-- the clauses, stated of the hand-written term
-- the clauses, stated of the hand-written term
-- the clauses, stated of the hand-written term
-- the clauses, stated of the hand-written term
-- the clauses, stated of the hand-written term
-- the clauses, stated of the hand-written term
-- the clauses, stated of the hand-written term
-- the clauses, stated of the hand-written term
-- the clauses, stated of the hand-written term
-- the clauses, stated of the hand-written term
-- the clauses, stated of the hand-written term
// ---- 11.9.2, 3: a block with no tuple is refused for the reason that holds, where that reason is
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! (harness/terms/fx; each is named as it is there). For a text that the rules admit: the clauses are
//! a `mod _ (…) where`, they are read as one text in which it is opened once, so that they share its
//! admits (`agree`). Every statement must hold by conversion. For a text that the rules refuse: the
//! compiled; each clause is then stated of the compiler's term (`stated`), and the compiler's term is stated
//! equal, at open arguments, to the term that was written by hand by the rules and that antt's kernel
//! refusal's variant.
//! The specification's own run texts for section 11, as far as the model's reader takes them
//! The texts are as they stand in the harness, less their `use` lines; but where a fixture's files stand in
//! variables, and a name is not applied to them again.
/// A block's refusal in a line: where it stands, and all its data. Members, calls and columns are counted from 0, the calls through
/// Forty members with three columns each stand before the fault. A search that went through their choices first would not end.
/// Reads the files in turn. It gives how many statements were read, or what went wrong: a refusal's
/// the block in the text's order.
/// variant, the reader's own words, or the statements that do not hold.
/// What is wrong with the block; the block; [`in_a_line`]; and the block mended, which is admitted.
/// What the one block of functions in `BLOCKS_OVER` and then `block` ends in: "admitted", or [`in_a_line`].
];
];
];
abbrev Bl : (y : ℕ) → L y → Type 0
abbrev c-1 : (m : ℕ) → Id ℕ (size·hand m (var m)) zero
abbrev c-1 : (x : ℕ) (v : D x) → Id ℕ (f·hand x (ds v)) (f·hand x v)
abbrev c-1 : (x : ℕ) → Id ℕ (f·hand x zero) zero
abbrev c-1 : (x : ℕ) → Id ℕ (f·hand x zero) zero
abbrev c-2 : (m : ℕ) (t : Tm m) → Id ℕ (size m (wk m t)) (suc (size m t))
abbrev c-2 : (m : ℕ) (t : Tm m) → Id ℕ (size·hand m (wk m t)) (suc (size·hand m t))
abbrev c-2 : (n : ℕ) → Id ℕ (f zero (suc n)) (f zero n)
abbrev c-2 : (n : ℕ) → Id ℕ (f zero (suc n)) (f zero n)
abbrev c-2 : (n : ℕ) → Id ℕ (f·hand zero (suc n)) (f·hand zero n)
abbrev c-2 : (n : ℕ) → Id ℕ (f·hand zero (suc n)) (f·hand zero n)
abbrev c-2 : Id ℕ (f zero dz) zero
abbrev c-2 : Id ℕ (f·hand zero dz) zero
abbrev c-3 : (m : ℕ) (t : Tm (suc m)) → Id ℕ (size m (lam m t)) (suc (size (suc m) t))
abbrev c-3 : (m : ℕ) (t : Tm (suc m)) → Id ℕ (size·hand m (lam m t)) (suc (size·hand (suc m) t))
abbrev c-3 : (m : ℕ) → Id ℕ (f (suc m) dz) (f m dz)
abbrev c-3 : (m : ℕ) → Id ℕ (f·hand (suc m) dz) (f·hand m dz)
abbrev c-3 : (m n : ℕ) → Id ℕ (f (suc m) (suc n)) (plus (f m (suc n)) (f (suc m) n))
abbrev c-3 : (m n : ℕ) → Id ℕ (f (suc m) (suc n)) (plus (f m (suc n)) (f (suc m) n))
abbrev c-3 : (m n : ℕ) → Id ℕ (f·hand (suc m) (suc n)) (plus (f·hand m (suc n)) (f·hand (suc m) n))
abbrev c-3 : (m n : ℕ) → Id ℕ (f·hand (suc m) (suc n)) (plus (f·hand m (suc n)) (f·hand (suc m) n))
abbrev c1 : (A : Type 0) (w : ℕ) (a : A) (f : Forest A) → Id ℕ (sizeT A w (node a f)) (suc (sizeF w A f))
abbrev c1 : (c : ℕ) (d : L (suc c)) → Id ℕ (g·hand c zero d) zero
abbrev c1 : (c : ℕ) → Id ℕ (f·hand c zero (l0 (suc c))) (suc c)
abbrev c1 : (f : Fo) → Id ℕ (st (nd f) zero) (sf f zero)
abbrev c1 : (n : ℕ) (f : Forest) → Id ℕ (sumT (node n f)) (plus n (sumF f))
abbrev c1 : (w a : ℕ) (f : Forest) → Id ℕ (sizeT w (node a f)) (suc (sizeF w f))
abbrev c1 : Id ℕ (dE zero ezero) zero
abbrev c2 : (A : Type 0) (w : ℕ) → Id ℕ (sizeF w A fnil) w
abbrev c2 : (c : ℕ) (t : L (suc c)) → Id ℕ (f c zero (l1 (suc c) t)) (suc (f c zero t))
abbrev c2 : (c : ℕ) (t : L (suc c)) → Id ℕ (f·hand c zero (l1 (suc c) t)) (suc (f·hand c zero t))
abbrev c2 : (c m : ℕ) → Id ℕ (g c (suc m) (l0 (suc c))) (g (suc c) m (l0 (suc (suc c))))
abbrev c2 : (c m : ℕ) → Id ℕ (g·hand c (suc m) (l0 (suc c))) (g·hand (suc c) m (l0 (suc (suc c))))
abbrev c2 : (f : Fo) (n : ℕ) → Id ℕ (st (nd f) (suc (suc n))) (plus (suc (st (nd f) n)) (sf f n))
abbrev c2 : (n : ℕ) (o : Odd n) → Id ℕ (dE (suc n) (esuc n o)) (suc (dO n o))
abbrev c2 : (n : ℕ) → Id Bool (ev (suc n)) (od n)
abbrev c2 : (t : Tree) (f : Forest) → Id ℕ (sumF (fcons t f)) (plus (sumT t) (sumF f))
abbrev c2 : (w : ℕ) → Id ℕ (sizeF w fnil) w
abbrev c3 : (A : Type 0) (w : ℕ) (t : Tree A) (f : Forest A) → Id ℕ (sizeF w A (fcons t f)) (plus (sizeT A zero t) (sizeF w A f))
abbrev c3 : (c m : ℕ) → Id ℕ (f c (suc m) (l0 (suc c))) (f (suc c) m (l0 (suc (suc c))))
abbrev c3 : (c m : ℕ) → Id ℕ (f·hand c (suc m) (l0 (suc c))) (f·hand (suc c) m (l0 (suc (suc c))))
abbrev c3 : (c m : ℕ) → Id ℕ (g c (suc m) (l1 (suc c) (l0 (suc c)))) (suc c)
abbrev c3 : (c m : ℕ) → Id ℕ (g·hand c (suc m) (l1 (suc c) (l0 (suc c)))) (suc c)
abbrev c3 : (n : ℕ) (e : Even n) → Id ℕ (dO (suc n) (osuc n e)) (suc (dE n e))
abbrev c3 : (t : Tr) (f : Fo) (n : ℕ) → Id ℕ (sf (fc t f) n) (plus (st t n) (sf f n))
abbrev c3 : (t : Tree) (f : Forest) → Id ℕ (trees (fcons t f)) (suc (plus (nodes t) (trees f)))
abbrev c3 : (w : ℕ) (t : Tree) (f : Forest) → Id ℕ (sizeF w (fcons t f)) (plus (sizeT zero t) (sizeF w f))
abbrev c3 : Id Bool (od zero) false
abbrev c4 : (c m : ℕ) (t : L (suc c)) → Id ℕ (f c (suc m) (l1 (suc c) t)) (f c (suc m) t)
abbrev c4 : (c m : ℕ) (t : L (suc c)) → Id ℕ (f·hand c (suc m) (l1 (suc c) t)) (f·hand c (suc m) t)
abbrev c4 : (c m : ℕ) (t : L (suc c)) → Id ℕ (g c (suc m) (l1 (suc c) (l1 (suc c) t))) (g c (suc m) t)
abbrev c4 : (c m : ℕ) (t : L (suc c)) → Id ℕ (g·hand c (suc m) (l1 (suc c) (l1 (suc c) t))) (g·hand c (suc m) t)
abbrev c4 : (n : ℕ) (f : Forest) → Id ℕ (nodes (node n f)) (trees f)
abbrev c4 : (n : ℕ) → Id Bool (od (suc n)) (ev n)
abbrev cl-1 : (A : Type 0) (a : A) → Id A (last·hand A zero (cons zero a nil)) a
abbrev cl-1 : (a : ℕ) → Id (Le2 a (suc a)) (sd·hand a (suc a) (lr (suc a))) (ls a a (lr a))
abbrev cl-1 : (a b : ℕ) → Id ℕ (f·hand (a , b) (r0 a b)) zero
abbrev cl-1 : (c : ℕ) → Id ℕ (g2·hand c (l0 (suc c))) zero
abbrev cl-1 : (c : ℕ) → Id ℕ (g2·hand c (l0 (suc c))) zero
abbrev cl-1 : (c : ℕ) → Id ℕ (g·hand c (l0 (suc c))) zero
abbrev cl-1 : (c b : ℕ) → Id ℕ (f·hand c (r0 (suc c , b))) b
abbrev cl-1 : (d : D2 zero) → Id ℕ (fh·hand zero d) zero
abbrev cl-1 : (n : ℕ) → Id ℕ (ack·hand zero n) (suc n)
abbrev cl-1 : (x y : ℕ) → Id ℕ (f3·hand x y (e0 (suc x) y)) zero
abbrev cl-2 : (A : Type 0) (k : ℕ) (a b : A) (u : Vec A k) → Id A (last A (suc k) (cons (suc k) a (cons k b u))) (last A k (cons k b u))
abbrev cl-2 : (A : Type 0) (k : ℕ) (a b : A) (u : Vec A k) → Id A (last·hand A (suc k) (cons (suc k) a (cons k b u))) (last·hand A k (cons k b u))
abbrev cl-2 : (a b : ℕ) (t : R2 (a , b)) → Id ℕ (f (suc a , b) (r1 a b t)) (suc (f (a , b) t))
abbrev cl-2 : (a b : ℕ) (t : R2 (a , b)) → Id ℕ (f·hand (suc a , b) (r1 a b t)) (suc (f·hand (a , b) t))
abbrev cl-2 : (a m : ℕ) (l : Le2 (suc a) m) → Id (Le2 a (suc m)) (sd a (suc m) (ls (suc a) m l)) (ls a m (sd a m l))
abbrev cl-2 : (a m : ℕ) (l : Le2 (suc a) m) → Id (Le2 a (suc m)) (sd·hand a (suc m) (ls (suc a) m l)) (ls a m (sd·hand a m l))
abbrev cl-2 : (c b : ℕ) (t : D (suc (suc c))) → Id ℕ (f c (r1 (suc c , b) t)) (f (suc c) t)
abbrev cl-2 : (c b : ℕ) (t : D (suc (suc c))) → Id ℕ (f·hand c (r1 (suc c , b) t)) (f·hand (suc c) t)
abbrev cl-2 : (k : ℕ) (t : L (suc k)) → Id ℕ (g (suc k) (l1 k t)) (suc (g k t))
abbrev cl-2 : (k : ℕ) (t : L (suc k)) → Id ℕ (g·hand (suc k) (l1 k t)) (suc (g·hand k t))
abbrev cl-2 : (k : ℕ) → Id ℕ (g2 (suc k) (l1 k (l0 (suc k)))) zero
abbrev cl-2 : (k : ℕ) → Id ℕ (g2 (suc k) (l1 k (l0 (suc k)))) zero
abbrev cl-2 : (k : ℕ) → Id ℕ (g2·hand (suc k) (l1 k (l0 (suc k)))) zero
abbrev cl-2 : (k : ℕ) → Id ℕ (g2·hand (suc k) (l1 k (l0 (suc k)))) zero
abbrev cl-2 : (m : ℕ) → Id ℕ (ack (suc m) zero) (ack m (suc zero))
abbrev cl-2 : (m : ℕ) → Id ℕ (ack·hand (suc m) zero) (ack·hand m (suc zero))
abbrev cl-2 : (n : ℕ) → Id ℕ (fh (suc n) (d0 (suc n))) (fh n (d0 n))
abbrev cl-2 : (n : ℕ) → Id ℕ (fh·hand (suc n) (d0 (suc n))) (fh·hand n (d0 n))
abbrev cl-2 : (x y : ℕ) (t : D3 (suc x) y) → Id ℕ (f3 x y (e1 (suc x) y t)) (suc (f3 x y t))
abbrev cl-2 : (x y : ℕ) (t : D3 (suc x) y) → Id ℕ (f3·hand x y (e1 (suc x) y t)) (suc (f3·hand x y t))
abbrev cl-3 : (j : ℕ) (t : L (suc j)) → Id ℕ (g2 (suc (suc j)) (l1 (suc j) (l1 j t))) (suc (g2 j t))
abbrev cl-3 : (j : ℕ) (t : L (suc j)) → Id ℕ (g2·hand (suc (suc j)) (l1 (suc j) (l1 j t))) (suc (g2·hand j t))
abbrev cl-3 : (j : ℕ) (u : L (suc j)) → Id ℕ (g2 (suc (suc j)) (l1 (suc j) (l1 j u))) (suc (g2 j u))
abbrev cl-3 : (j : ℕ) (u : L (suc j)) → Id ℕ (g2·hand (suc (suc j)) (l1 (suc j) (l1 j u))) (suc (g2·hand j u))
abbrev cl-3 : (m n : ℕ) → Id ℕ (ack (suc m) (suc n)) (ack m (ack (suc m) n))
abbrev cl-3 : (m n : ℕ) → Id ℕ (ack·hand (suc m) (suc n)) (ack·hand m (ack·hand (suc m) n))
abbrev cl-3 : (n : ℕ) (t : D2 (suc n)) → Id ℕ (fh (suc n) (d1 (suc n) t)) (fh (suc n) t)
abbrev cl-3 : (n : ℕ) (t : D2 (suc n)) → Id ℕ (fh·hand (suc n) (d1 (suc n) t)) (fh·hand (suc n) t)
abbrev cl-ack-0 : (a₅ : ℕ) → Id (ℕ) (ack zero a₅) (suc a₅)
abbrev cl-ack-0 : (a₅ : ℕ) → Id (ℕ) (ack·hand zero a₅) (suc a₅)
abbrev cl-ack-1 : (m₁ : ℕ) → Id (ℕ) (ack (suc m₁) zero) (ack m₁ (suc zero))
abbrev cl-ack-1 : (m₁ : ℕ) → Id (ℕ) (ack·hand (suc m₁) zero) (ack·hand m₁ (suc zero))
abbrev cl-ack-2 : (m₁ : ℕ) (n₁ : ℕ) → Id (ℕ) (ack (suc m₁) (suc n₁)) (ack m₁ (ack (suc m₁) n₁))
abbrev cl-ack-2 : (m₁ : ℕ) (n₁ : ℕ) → Id (ℕ) (ack·hand (suc m₁) (suc n₁)) (ack·hand m₁ (ack·hand (suc m₁) n₁))
abbrev cl-merge-0 : Id (List ℕ) (merge lnil lnil) (lnil)
abbrev cl-merge-0 : Id (List ℕ) (merge·hand lnil lnil) (lnil)
abbrev cl-merge-1 : (y₁ : ℕ) (ys₁ : List ℕ) → Id (List ℕ) (merge lnil (lcons y₁ ys₁)) (lcons y₁ ys₁)
abbrev cl-merge-1 : (y₁ : ℕ) (ys₁ : List ℕ) → Id (List ℕ) (merge·hand lnil (lcons y₁ ys₁)) (lcons y₁ ys₁)
abbrev cl-merge-2 : (x₁ : ℕ) (xs₁ : List ℕ) → Id (List ℕ) (merge (lcons x₁ xs₁) lnil) (lcons x₁ xs₁)
abbrev cl-merge-2 : (x₁ : ℕ) (xs₁ : List ℕ) → Id (List ℕ) (merge·hand (lcons x₁ xs₁) lnil) (lcons x₁ xs₁)
abbrev cl-merge-3 : (x₁ : ℕ) (xs₁ : List ℕ) (y₂ : ℕ) (ys₂ : List ℕ) → Id (List ℕ) (merge (lcons x₁ xs₁) (lcons y₂ ys₂)) (ite (le x₁ y₂) (lcons x₁ (merge xs₁ (lcons y₂ ys₂))) (lcons y₂ (merge (lcons x₁ xs₁) ys₂)))
abbrev cl-merge-3 : (x₁ : ℕ) (xs₁ : List ℕ) (y₂ : ℕ) (ys₂ : List ℕ) → Id (List ℕ) (merge·hand (lcons x₁ xs₁) (lcons y₂ ys₂)) (ite (le x₁ y₂) (lcons x₁ (merge·hand xs₁ (lcons y₂ ys₂))) (lcons y₂ (merge·hand (lcons x₁ xs₁) ys₂)))
abbrev cl-tabulate-0 : (A : Type 0) (a₃ : Fin zero → A) → Id (Vec A zero) (tabulate {A = A} {n = zero} a₃) (nil)
abbrev cl-tabulate-0 : (A : Type 0) (a₃ : Fin zero → A) → Id (Vec A zero) (tabulate·hand {A = A} {n = zero} a₃) (nil)
abbrev cl-tabulate-1 : (A : Type 0) (m₁ : ℕ) (a₄ : Fin (suc m₁) → A) → Id (Vec A (suc m₁)) (tabulate {A = A} {n = suc m₁} a₄) (cons (a₄ fz) (tabulate {A = A} {n = m₁} (λ i. a₄ (fs i))))
abbrev cl-tabulate-1 : (A : Type 0) (m₁ : ℕ) (a₄ : Fin (suc m₁) → A) → Id (Vec A (suc m₁)) (tabulate·hand {A = A} {n = suc m₁} a₄) (cons (a₄ fz) (tabulate·hand {A = A} {n = m₁} (λ i. a₄ (fs i))))
abbrev d2 : (n : ℕ) (r : Row n) → Id ℕ (size (node n r)) (suc (sizes n r))
abbrev d3 : (n : ℕ) (t : Tree) (r : Row n) → Id ℕ (sizes (suc n) (more n (held t) r)) (plus (size t) (plus (depth t) (sizes n r)))
abbrev d4 : (n : ℕ) (t : Tree) (r : Row n) → Id ℕ (depth (node (suc n) (more n (held t) r))) (suc (depth t))
abbrev f : ℕ → ⊥ → ℕ
abbrev g : ℕ → ℕ
abbrev g : ℕ → ℕ
abbrev g : ℕ → ℕ
abbrev k : ℕ → ℕ
abbrev m2 : Id ℕ (sizeF fnil) zero
abbrev m3 : (t : Tree) (f : Forest) → Id ℕ (sizeF (fcons t f)) (plus (sizeT t) (sizeF f))
abbrev mutual
abbrev mutual
abbrev mutual
abbrev mutual
abbrev mutual
abbrev mutual
abbrev mutual
abbrev mutual
abbrev mutual
abbrev mutual
abbrev mutual
abbrev plus : ℕ → ℕ → ℕ
abbrev plus : ℕ → ℕ → ℕ
abbrev plus : ℕ → ℕ → ℕ
abbrev plus : ℕ → ℕ → ℕ
abbrev plus : ℕ → ℕ → ℕ
abbrev plus : ℕ → ℕ → ℕ
abbrev pub apQ : (A : Type 0) (B : A → Type 0) (u v : (x : A) × B x) (q₁ : Id A (u.0) (v.0)) (q₂ : Id (B (v.0)) (J A (u.0) (λ k _. B k) (u.1) (v.0) q₁) (v.1)) → Id ((x : A) × B x) u v
abbrev pub down : {n : ℕ} → Q (suc n) → Q n
abbrev pub dp·hand : T → ℕ → ℕ
abbrev pub g2·hand : (c : ℕ) → L (suc c) → ℕ
abbrev pub g2·hand : (c : ℕ) → L (suc c) → ℕ
abbrev pub g·hand : (c n : ℕ) → L (suc c) → ℕ
abbrev pub ite : {A : Type 0} → Bool → A → A → A
abbrev pub last·hand : (A : Type 0) (n : ℕ) → Vec A (suc n) → A
abbrev pub le : ℕ → ℕ → Bool
abbrev pub ncQ : (A : Type 0) (B : A → Type 0) (G : Type 0) (u v : (x : A) × B x) (q : Id ((x : A) × B x) u v) → ((q₁ : Id A (u.0) (v.0)) (q₂ : Id (B (v.0)) (J A (u.0) (λ k _. B k) (u.1) (v.0) q₁) (v.1)) (α : Id (Id ((x : A) × B x) u v) q (apQ A B u v q₁ q₂)) → G) → G
abbrev pub plus : ℕ → ℕ → ℕ
abbrev pub plus : ℕ → ℕ → ℕ
abbrev pub plus : ℕ → ℕ → ℕ
abbrev pub plus : ℕ → ℕ → ℕ
abbrev pub plus : ℕ → ℕ → ℕ
abbrev pub plus : ℕ → ℕ → ℕ
abbrev pub plus : ℕ → ℕ → ℕ
abbrev pub the : (A : Type 0) → A → A
abbrev pub the : (A : Type 0) → A → A
abbrev wl-ack-0 : (a₈ : ℕ) (a₉ : ℕ) (a₁₀ : ℕ) → Id (ℕ) (ack zero a₁₀) (suc a₁₀)
abbrev wl-ack-0 : (a₈ : ℕ) (a₉ : ℕ) (a₁₀ : ℕ) → Id (ℕ) (ack·hand zero a₁₀) (suc a₁₀)
abbrev wl-ack-1 : (a₁₁ : ℕ) (a₁₂ : ℕ) (f1₁ : ℕ) (a₁₃ : ℕ) → Id (ℕ) (ack (suc f1₁) zero) (ack f1₁ (suc zero))
abbrev wl-ack-1 : (a₁₁ : ℕ) (a₁₂ : ℕ) (f1₁ : ℕ) (a₁₃ : ℕ) → Id (ℕ) (ack·hand (suc f1₁) zero) (ack·hand f1₁ (suc zero))
abbrev wl-ack-2 : (a₁₄ : ℕ) (a₁₅ : ℕ) (f1₂ : ℕ) (a₁₆ : ℕ) (f1₃ : ℕ) → Id (ℕ) (ack (suc f1₂) (suc f1₃)) (ack f1₂ (ack (suc f1₂) f1₃))
abbrev wl-ack-2 : (a₁₄ : ℕ) (a₁₅ : ℕ) (f1₂ : ℕ) (a₁₆ : ℕ) (f1₃ : ℕ) → Id (ℕ) (ack·hand (suc f1₂) (suc f1₃)) (ack·hand f1₂ (ack·hand (suc f1₂) f1₃))
abbrev wl-merge-0 : (a₉ : List ℕ) (a₁₀ : List ℕ) (a₁₁ : List ℕ) → Id (List ℕ) (merge lnil lnil) (lnil)
abbrev wl-merge-0 : (a₉ : List ℕ) (a₁₀ : List ℕ) (a₁₁ : List ℕ) → Id (List ℕ) (merge·hand lnil lnil) (lnil)
abbrev wl-merge-1 : (a₁₂ : List ℕ) (a₁₃ : List ℕ) (a₁₄ : List ℕ) (f1₁ : ℕ) (f2₁ : List ℕ) → Id (List ℕ) (merge lnil (lcons f1₁ f2₁)) (lcons f1₁ f2₁)
abbrev wl-merge-1 : (a₁₂ : List ℕ) (a₁₃ : List ℕ) (a₁₄ : List ℕ) (f1₁ : ℕ) (f2₁ : List ℕ) → Id (List ℕ) (merge·hand lnil (lcons f1₁ f2₁)) (lcons f1₁ f2₁)
abbrev wl-merge-2 : (a₁₅ : List ℕ) (a₁₆ : List ℕ) (f1₂ : ℕ) (f2₂ : List ℕ) (a₁₇ : List ℕ) → Id (List ℕ) (merge (lcons f1₂ f2₂) lnil) (lcons f1₂ f2₂)
abbrev wl-merge-2 : (a₁₅ : List ℕ) (a₁₆ : List ℕ) (f1₂ : ℕ) (f2₂ : List ℕ) (a₁₇ : List ℕ) → Id (List ℕ) (merge·hand (lcons f1₂ f2₂) lnil) (lcons f1₂ f2₂)
abbrev wl-merge-3 : (a₁₈ : List ℕ) (a₁₉ : List ℕ) (f1₃ : ℕ) (f2₃ : List ℕ) (a₂₀ : List ℕ) (f1₄ : ℕ) (f2₄ : List ℕ) → Id (List ℕ) (merge (lcons f1₃ f2₃) (lcons f1₄ f2₄)) (ite (le f1₃ f1₄) (lcons f1₃ (merge f2₃ (lcons f1₄ f2₄))) (lcons f1₄ (merge (lcons f1₃ f2₃) f2₄)))
abbrev wl-merge-3 : (a₁₈ : List ℕ) (a₁₉ : List ℕ) (f1₃ : ℕ) (f2₃ : List ℕ) (a₂₀ : List ℕ) (f1₄ : ℕ) (f2₄ : List ℕ) → Id (List ℕ) (merge·hand (lcons f1₃ f2₃) (lcons f1₄ f2₄)) (ite (le f1₃ f1₄) (lcons f1₃ (merge·hand f2₃ (lcons f1₄ f2₄))) (lcons f1₄ (merge·hand (lcons f1₃ f2₃) f2₄)))
abbrev wl-tabulate-0 : (A₁ : Type 0) (n₂ : ℕ) (a₅ : Fin n₂ → A₁) (a₆ : Fin zero → A₁) → Id (Vec A₁ zero) (tabulate {A = A₁} {n = zero} a₆) (nil)
abbrev wl-tabulate-0 : (A₁ : Type 0) (n₂ : ℕ) (a₅ : Fin n₂ → A₁) (a₆ : Fin zero → A₁) → Id (Vec A₁ zero) (tabulate·hand {A = A₁} {n = zero} a₆) (nil)
abbrev wl-tabulate-1 : (A₂ : Type 0) (n₃ : ℕ) (a₇ : Fin n₃ → A₂) (f1₁ : ℕ) (a₈ : Fin (suc f1₁) → A₂) → Id (Vec A₂ (suc f1₁)) (tabulate {A = A₂} {n = suc f1₁} a₈) (cons (a₈ fz) (tabulate {A = A₂} {n = f1₁} (λ i. a₈ (fs i))))
abbrev wl-tabulate-1 : (A₂ : Type 0) (n₃ : ℕ) (a₇ : Fin n₃ → A₂) (f1₁ : ℕ) (a₈ : Fin (suc f1₁) → A₂) → Id (Vec A₂ (suc f1₁)) (tabulate·hand {A = A₂} {n = suc f1₁} a₈) (cons (a₈ fz) (tabulate·hand {A = A₂} {n = f1₁} (λ i. a₈ (fs i))))
ack (suc m) (suc n) = ack m (ack (suc m) n)"##,
ack (suc m) (suc n) = ack m (ack (suc m) n)"##,
ack (suc m) zero = ack m (suc zero)
ack (suc m) zero = ack m (suc zero)
ack zero n = suc n
ack zero n = suc n
ack·hand a₁ a₂ = (elim a₁ as (λ a₃. (a₄ : ℕ) → ℕ) [ zero ↦ λ a₅. suc a₅ | suc (m₁ → h₁) ↦ λ a₆. elim a₆ as (λ a₇. ℕ) [ zero ↦ h₁ (suc zero) | suc (n₁ → h₂) ↦ h₁ h₂ ] ]) a₂
ack·hand x₁ x₂ = (elim x₁ as (λ x'. (y : ℕ) → ℕ)
agree a c x = refl"##,
agree A n x = refl"##,
agree c n d = refl"##,
agree c n d = refl"##,
agree c v = refl"##,
agree c x = refl"##,
agree c x = refl"##,
agree c x = refl"##,
agree k d = refl"##,
agree n x = refl"##,
agree p x = refl"##,
agree t b = refl"##,
agree x d = refl"##,
agree x y v = refl"##,
agree x₁ x₂ = refl"##,
agree x₁ x₂ = refl"##,
agree x₁ x₂ = refl"##,
agree-ack z1· z2· = refl"##,
agree-merge z1· z2· = refl"##,
agree-tabulate A n z1· = refl"##,
apQ A B u v q₁ q₂ = J A (u.0) (λ b e. (r : B b) → Id (B b) (J A (u.0) (λ k _. B k) (u.1) b e) r → Id ((x : A) × B x) u (b , r)) (λ r e₂. J (B (u.0)) (u.1) (λ r' _. Id ((x : A) × B x) u (u.0 , r')) refl r e₂) (v.0) q₁ (v.1) q₂
Bl y x = L.Below {0} P y x
c-1 m = refl
c-1 m = refl
c-1 x = refl
c-1 x = refl
c-1 x = refl
c-1 x = refl
c-1 x v = refl
c-1 x v = refl
c-2 = refl
c-2 = refl
c-2 m t = refl
c-2 m t = refl
c-2 n = refl
c-2 n = refl
c-2 n = refl
c-2 n = refl
c-3 m = refl"##,
c-3 m = refl"##,
c-3 m n = refl"##,
c-3 m n = refl"##,
c-3 m n = refl"##,
c-3 m n = refl"##,
c-3 m t = refl"##,
c-3 m t = refl"##,
c1 = refl
c1 = refl
c1 A w a f = refl
c1 c = refl
c1 c = refl
c1 c d = refl
c1 c d = refl
c1 f = refl
c1 n f = refl
c1 w a f = refl
c2 A w = refl
c2 c m = refl
c2 c m = refl
c2 c t = refl
c2 c t = refl
c2 f n = refl
c2 n = refl
c2 n o = refl
c2 t f = refl
c2 w = refl
c3 = refl
c3 A w t f = refl"##],
c3 c m = refl
c3 c m = refl
c3 c m = refl
c3 c m = refl
c3 n e = refl"##],
c3 t f = refl
c3 t f n = refl"##],
c3 w t f = refl"##],
c4 c m t = refl"##,
c4 c m t = refl"##,
c4 c m t = refl"##,
c4 c m t = refl"##,
c4 n = refl"##,
c4 n f = refl"##],
cl-1 : (b : ℕ) → Id ℕ (dp·hand lf b) b
cl-1 = refl
cl-1 a = refl
cl-1 a = refl
cl-1 A a = refl
cl-1 A a = refl
cl-1 a b = refl
cl-1 a b = refl
cl-1 b = refl
cl-1 b = refl
cl-1 c = refl
cl-1 c = refl
cl-1 c = refl
cl-1 c = refl
cl-1 c = refl
cl-1 c = refl
cl-1 c b = refl
cl-1 c b = refl
cl-1 d = refl
cl-1 d = refl
cl-1 n = refl
cl-1 n = refl
cl-1 x y = refl
cl-1 x y = refl
cl-2 : (g : ℕ → T) (b : ℕ) → Id ℕ (dp (nd g) b) (suc (dp (g b) (suc b)))
cl-2 : (g : ℕ → T) (b : ℕ) → Id ℕ (dp·hand (nd g) b) (suc (dp·hand (g b) (suc b)))
cl-2 : (n : ℕ) → Id {0} Bool (even (suc n)) (odd n)
cl-2 a b t = refl"##,
cl-2 a b t = refl"##,
cl-2 A k a b u = refl"##,
cl-2 A k a b u = refl"##,
cl-2 a m l = refl"##,
cl-2 a m l = refl"##,
cl-2 c b t = refl"##,
cl-2 c b t = refl"##,
cl-2 g b = refl"##,
cl-2 g b = refl"##,
cl-2 k = refl
cl-2 k = refl
cl-2 k = refl
cl-2 k = refl
cl-2 k t = refl"##,
cl-2 k t = refl"##,
cl-2 m = refl
cl-2 m = refl
cl-2 n = refl
cl-2 n = refl
cl-2 n = refl
cl-2 x y t = refl"##,
cl-2 x y t = refl"##,
cl-3 : Id {0} Bool (odd zero) false
cl-3 = refl
cl-3 j t = refl"##,
cl-3 j t = refl"##,
cl-3 j u = refl"##,
cl-3 j u = refl"##,
cl-3 m n = refl"##,
cl-3 m n = refl"##,
cl-3 n t = refl"##,
cl-3 n t = refl"##,
cl-4 : (n : ℕ) → Id {0} Bool (odd (suc n)) (even n)
cl-4 n = refl"##,
cl-ack-0 a₅ = refl
cl-ack-0 a₅ = refl
cl-ack-1 m₁ = refl
cl-ack-1 m₁ = refl
cl-ack-2 m₁ n₁ = refl
cl-ack-2 m₁ n₁ = refl
cl-merge-0  = refl
cl-merge-0  = refl
cl-merge-1 y₁ ys₁ = refl
cl-merge-1 y₁ ys₁ = refl
cl-merge-2 x₁ xs₁ = refl
cl-merge-2 x₁ xs₁ = refl
cl-merge-3 x₁ xs₁ y₂ ys₂ = refl
cl-merge-3 x₁ xs₁ y₂ ys₂ = refl
cl-tabulate-0 A a₃ = refl
cl-tabulate-0 A a₃ = refl
cl-tabulate-1 A m₁ a₄ = refl
cl-tabulate-1 A m₁ a₄ = refl
const ADMITTED: &[(&str, &[&str])] = &[
const BLOCKS_OVER: &str = r##"data ℕ : Type 0 where
const NO_TUPLE: &[(&str, &str, &str, &str)] = &[
const REFUSED: &[(&str, &str, &[&str])] = &[
d1 n t r = refl
d2 n r = refl
d3 n t r = refl
d4 n t r = refl"##,
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Li (A : Type 0) : Type 0 where
data Li (A : Type 0) : Type 0 where
data Li (A : Type 0) : Type 0 where
data Li (A : Type 0) : Type 0 where
data Li (A : Type 0) : Type 0 where
data Wq (F : Type 0) (Q : F → Type 0) (u : F) (v : Q u) : Type 0 where
data ⊥ : Type 0 where
down v = q"##,
dp (nd g) b = suc (dp (g b) (suc b))"##,
dp lf b = b
dp·hand t b = (elim t as (λ _. (b' : ℕ) → ℕ)
f (suc m) (suc n) = plus (f m (suc n)) (f (suc m) n)"##,
f (suc m) (suc n) = plus (f m (suc n)) (f (suc m) n)"##,
f (suc m) dz = f m dz"##,
f (suc n) = f n
f (suc n) = zero
f a (d0 k) = zero
f a (d1 k t) = suc (f a t)"##,
f a b (l1 t) = f (suc a) b t"##,
f a b l0 = a
f c (r0 p) = p.1
f c (r1 p t) = f (suc c) t"##,
f c (suc m) (l0 k) = f (suc c) m (l0 (suc k))
f c (suc m) (l1 k t) = f c (suc m) t"##,
f c zero (l0 k) = k
f c zero (l1 k t) = suc (f c zero t)
f n y = elim y [ ]"##,
f p (r0 a b) = zero
f p (r1 a b t) = suc (f _ t)"##,
f x (ds v) = f x v
f x = x
f x zero = zero
f x zero = zero
f zero (suc n) = f zero n
f zero (suc n) = f zero n
f zero = zero
f zero = zero
f zero dz = zero
f {n = suc n} v = f (down v)"##,
f {n = zero} v = zero
f3 x y (e0 a b) = zero
f3 x y (e1 a b t) = suc (f3 x y t)"##,
f3·hand x y v = (elim v as (λ i j _. (x° y° : ℕ) (q₁ : Id ℕ i (suc x°)) (q₂ : Id ℕ j y°) → ℕ)
fh (suc n) (d0 _) = fh n (d0 n)
fh (suc n) (d1 _ t) = fh (suc n) t"##,
fh zero d = zero
fh·hand k d = (elim k as (λ x'. (d° : D2 x') → ℕ)
first (node _ (more n (held t) r)) = suc (first t)
first (node _ end) = zero
fn a_block_with_no_tuple_is_refused_for_the_reason_that_holds_where_it_holds() {
fn a_late_fault_is_found_without_going_through_the_earlier_members_choices() {
fn in_a_line(block: &[Function<M>], why: &Why<M>, at: Span) -> String {
fn refusal(why: &Why<M>) -> &'static str {
fn run(files: &[&str]) -> Result<usize, String> {
fn the_block_ends_in(block: &str) -> String {
fn the_compilers_term_converts_with_the_term_written_by_hand() {
fn two_data_types_in_one_block_are_told_at_the_member_that_differs() {
fn what_the_rules_refuse_is_refused_by_its_own_premise() {
f·hand c n d = (elim n as (λ _. (c° : ℕ) (d° : L (suc c°)) → ℕ)
f·hand c x = (elim x as (λ y x'. (c° : ℕ) (q : Id ℕ y (suc c°)) → ℕ)
f·hand p x = (elim x as (λ y _. (p° : ℕ × ℕ) (q : Id (ℕ × ℕ) y p°) → ℕ)
f·hand x₁ x₂ = (elim x₂ as (λ _. (x° : ℕ) → ℕ)
f·hand x₁ x₂ = (elim x₂ as (λ _. (x° : ℕ) → ℕ)
f·hand x₁ x₂ = elim x₂ as (λ _. ℕ)
g (suc n) = f n"##,
g (suc n) = g n
g _ (l0 _) = zero
g _ (l1 k t) = suc (g k t)"##,
g c (suc m) (l0 k) = g (suc c) m (l0 (suc k))
g c (suc m) (l1 k (l0 j)) = k
g c (suc m) (l1 k (l1 j t)) = g c (suc m) t"##,
g c zero d = zero
g n = f n"##,
g x = zero"##,
g zero = zero
g zero = zero
g2 c (l0 k) = zero
g2 c (l0 k) = zero
g2 c (l1 k (l0 j)) = zero
g2 c (l1 k (l0 j)) = zero
g2 c (l1 k (l1 j t)) = suc (g2 _ t)"##,
g2 c (l1 k (l1 j t)) = suc (g2 _ t)"##,
g2·hand c v = L.rec_below {0} PL (λ y y' H c° q. J' ℕ (suc c°) (λ y₂ _. (y₃ : L y₂) (H₂ : L.Below {0} PL y₂ y₃) → ℕ)
g2·hand c x = L.rec_below {0} P (λ y x' H c° q.
g·hand c n d = (elim n as (λ _. (c° : ℕ) (d° : L (suc c°)) → ℕ)
g·hand c x = (elim x as (λ y x'. (c° : ℕ) (q : Id ℕ y (suc c°)) → ℕ)
hs n (holds (suc m)) = hs m (holds m)"##,
hs n (holds zero) = zero
ite false a b = b"##,
ite true a b = a
k n = n"##,
last A _ (cons _ a (cons k b u)) = last A k (cons k b u)"##,
last A _ (cons _ a nil) = a
last·hand A n x = (elim x as (λ y x'. (n° : ℕ) (q : Id ℕ y (suc n°)) → A)
le (suc m) (suc n) = le m n
le (suc m) zero = false
le zero n = true
m1 n f = refl
m2 = refl
m3 t f = refl"##,
merge (lcons x xs) (lcons y ys) = ite (le x y) (lcons x (merge xs (lcons y ys))) (lcons y (merge (lcons x xs) ys))"##,
merge (lcons x xs) lnil = lcons x xs
merge lnil (lcons y ys) = lcons y ys
merge lnil lnil = lnil
merge·hand a₁ a₂ = (elim a₁ as (λ a₃. (a₄ : List ℕ) → List ℕ) [ lnil ↦ λ a₅. elim a₅ as (λ a₆. List ℕ) [ lnil ↦ lnil | lcons y₁ ys₁ ↦ lcons y₁ ys₁ ] | lcons x₁ (xs₁ → h₁) ↦ λ a₇. elim a₇ as (λ a₈. List ℕ) [ lnil ↦ lcons x₁ xs₁ | lcons y₂ (ys₂ → h₂) ↦ ite (le x₁ y₂) (lcons x₁ (h₁ (lcons y₂ ys₂))) (lcons y₂ h₂) ] ]) a₂
mod _ (FF : Type 0) (QF : FF → Type 0) where
mutual
mutual
mutual
mutual
mutual
mutual
mutual
mutual
ncQ A B G u v q = J ((x : A) × B x) u (λ v' e'. ((q₁ : Id A (u.0) (v'.0)) (q₂ : Id (B (v'.0)) (J A (u.0) (λ k _. B k) (u.1) (v'.0) q₁) (v'.1)) (α : Id (Id ((x : A) × B x) u v') e' (apQ A B u v' q₁ q₂)) → G) → G) (λ κ. κ refl refl refl) v q
P y x = (c° : ℕ) (q : Id ℕ y (suc c°)) → ℕ
P y x = (c° : ℕ) → Id ℕ y (suc c°) → ℕ
PL y _ = (c° : ℕ) (q : Id ℕ y (suc c°)) → ℕ
plus (suc m) n = suc (plus m n)
plus (suc m) n = suc (plus m n)
plus (suc m) n = suc (plus m n)
plus (suc m) n = suc (plus m n)
plus (suc m) n = suc (plus m n)
plus (suc m) n = suc (plus m n)
plus (suc m) n = suc (plus m n)
plus (suc m) n = suc (plus m n)
plus (suc m) n = suc (plus m n)
plus x y = (elim x as (λ _. ℕ → ℕ) [ zero ↦ λ n. n | suc (m → h) ↦ λ n. suc (h n) ]) y
plus x y = (elim x as (λ _. ℕ → ℕ) [ zero ↦ λ n. n | suc (m → h) ↦ λ n. suc (h n) ]) y
plus x y = (elim x as (λ _. ℕ → ℕ) [ zero ↦ λ n. n | suc (m → h) ↦ λ n. suc (h n) ]) y"##,
plus x y = (elim x as (λ _. ℕ → ℕ) [ zero ↦ λ n. n | suc (m → h) ↦ λ n. suc (h n) ]) y"##,
plus zero n = n
plus zero n = n
plus zero n = n
plus zero n = n
plus zero n = n
plus zero n = n
plus zero n = n
plus zero n = n
plus zero n = n
pub data Bool : Type 0 where
pub data Bool : Type 0 where
pub data Bool : Type 0 where
pub data Bool : Type 0 where
pub data Bool : Type 0 where
pub data D (p : ℕ) : ℕ → Type 0 where
pub data D (p : ℕ) : ℕ → Type 0 where
pub data D (x : ℕ) : Type 0 where
pub data D : ℕ → Type 0 where
pub data D2 : ℕ → Type 0 where
pub data D2 : ℕ → Type 0 where
pub data D3 : ℕ → ℕ → Type 0 where
pub data Fin : ℕ → Type 0 where
pub data Fin : ℕ → Type 0 where
pub data Fin : ℕ → Type 0 where
pub data Holds : ℕ → Type 0 where
pub data L (b : ℕ) : Type 0 where
pub data L : ℕ → Type 0 where
pub data L : ℕ → Type 0 where
pub data L : ℕ → Type 0 where
pub data L : ℕ → Type 0 where
pub data L : ℕ → Type 0 where
pub data Le : ℕ → ℕ → Type 0 where
pub data Le : ℕ → ℕ → Type 0 where
pub data Le : ℕ → ℕ → Type 0 where
pub data Le2 : ℕ → ℕ → Type 0 where
pub data List (A : Type 0) : Type 0 where
pub data Q (x : ℕ) : Type 0 where
pub data R2 : ℕ × ℕ → Type 0 where
pub data T : Type 0 where
pub data Tm : ℕ → Type 0 where
pub data Vec (A : Type 0) : ℕ → Type 0 where
pub data Vec (A : Type 0) : ℕ → Type 0 where
pub data Vec (A : Type 0) : ℕ → Type 0 where
pub data Vec (A : Type 0) : ℕ → Type 0 where
pub data Vec (A : Type 0) : ℕ → Type 0 where
pub data ℕ : Type 0 where
pub data ℕ : Type 0 where
pub data ℕ : Type 0 where
pub data ⊥ : Type 0 where
pub data ⊥ : Type 0 where
pub data ⊥ : Type 0 where
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod agree"##,
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod hand
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src
pub mod src"##,
pub mod src"##,
pub mod src"##,
pub mod src"##,
pub mod src"##,
pub mod src"##,
pub mod stated
pub mod stated
pub mod stated
pub mod stated
pub mod stated
pub mod stated
pub mod stated
pub mod stated
pub mod stated
pub mod stated
pub mod stated
pub mod stated
pub mod stated
pub mod stated
pub mod stated
pub mod stated
pub mod stated
pub mod stated
pub mod stated
pub mod stated
pub mod stated
pub mod stated
pub mod stated
pub mod stated
pub mod stated
sd a _ (lr _) = ls a a (lr a)
sd a _ (ls _ m l) = ls a m (sd a m l)"##,
sd·hand a c x = (elim x as (λ y1 y2 x'. (a° c° : ℕ) (q1 : Id ℕ y1 (suc a°)) (q2 : Id ℕ y2 c°) → Le2 a° c°)
size n (lam m t) = suc (size (suc m) t)"##,
size n (var m) = zero
size n (wk m t) = suc (size m t)
size·hand n x = (elim x as (λ y x'. (n° : ℕ) (q : Id ℕ y n°) → ℕ)
tabulate {n = suc m} f = cons (f fz) (tabulate  {n = m} (λ i. f (fs i)))"##,
tabulate {n = zero} f = nil
tabulate·hand {A} {n} a₁ = (elim n as (λ n₁. (a₂ : Fin n₁ → A) → Vec A n₁) [ zero ↦ λ a₃. nil | suc (m₁ → h₁) ↦ λ a₄. cons (a₄ fz) (h₁ (λ i. a₄ (fs i))) ]) a₁
the A x = x
the A x = x
the A x = x
the A x = x
the A x = x
use crate::model::read::{Program, Serve};
use crate::model::{M, Model, Span};
use crate::text::Function;
use crate::why::{Ended, Why};
use crate::{rec, tree};
use std::rc::Rc;
wl-ack-0 a₈ a₉ a₁₀ = refl
wl-ack-0 a₈ a₉ a₁₀ = refl
wl-ack-1 a₁₁ a₁₂ f1₁ a₁₃ = refl
wl-ack-1 a₁₁ a₁₂ f1₁ a₁₃ = refl
wl-ack-2 a₁₄ a₁₅ f1₂ a₁₆ f1₃ = refl"##,
wl-ack-2 a₁₄ a₁₅ f1₂ a₁₆ f1₃ = refl"##,
wl-merge-0 a₉ a₁₀ a₁₁ = refl
wl-merge-0 a₉ a₁₀ a₁₁ = refl
wl-merge-1 a₁₂ a₁₃ a₁₄ f1₁ f2₁ = refl
wl-merge-1 a₁₂ a₁₃ a₁₄ f1₁ f2₁ = refl
wl-merge-2 a₁₅ a₁₆ f1₂ f2₂ a₁₇ = refl
wl-merge-2 a₁₅ a₁₆ f1₂ f2₂ a₁₇ = refl
wl-merge-3 a₁₈ a₁₉ f1₃ f2₃ a₂₀ f1₄ f2₄ = refl"##,
wl-merge-3 a₁₈ a₁₉ f1₃ f2₃ a₂₀ f1₄ f2₄ = refl"##,
wl-tabulate-0 A₁ n₂ a₅ a₆ = refl
wl-tabulate-0 A₁ n₂ a₅ a₆ = refl
wl-tabulate-1 A₂ n₃ a₇ f1₁ a₈ = refl"##,
wl-tabulate-1 A₂ n₃ a₇ f1₁ a₈ = refl"##,
}
}
}
}
}
}
}
}
}
